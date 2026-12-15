import copy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from check_declaration_catalog import validate, validate_completed_catalog, validate_retained_catalog
from generate_declaration_catalog import (
    cached_presentations, collector_source, export_explorer_data, generate,
    module_fingerprints, save_presentations,
)
from export_module_import_graph import export_modules


def fixture():
    rows = []
    # Both directions across theorem/definition boundaries and both reference categories.
    for name, kind, types, values in [
        ("a", "theorem", ["b"], ["c"]),
        ("b", "def", ["c"], ["d"]),
        ("c", "theorem", [], ["d"]),
        ("d", "def", [], []),
    ]:
        rows.append(dict(name=name, module="LeanCondensedMatter.Fixture", kind=kind,
                         generated=False, projection=False, sourceFile="LeanCondensedMatter/Fixture.lean",
                         sourceLine=1, sourceColumn=0, statement="Nat",
                         typeDependencies=types, valueDependencies=values,
                         dependencies=sorted(set(types + values)), dependents=[]))
    for row in rows:
        row["dependents"] = sorted(other["name"] for other in rows
                                   if row["name"] in other["dependencies"])
    return rows


class CatalogTests(unittest.TestCase):
    def test_explorer_imports_every_source_module(self):
        root = Path(__file__).resolve().parents[1]
        source = (root / "scripts/TheoremCatalog.lean").read_text(encoding="utf-8")
        modules = [row["name"] for row in export_modules()["modules"]]
        expanded = collector_source(source, modules)
        imports = {line.removeprefix("import ") for line in expanded.splitlines()
                   if line.startswith("import ")}
        self.assertTrue(set(modules) <= imports)
        self.assertIn("LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D", imports)
        # The legacy collector must retain its public-umbrella import boundary.
        self.assertNotIn("import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D\n", source)

    def test_full_collection_preserves_the_legacy_audit(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "scripts/TheoremCatalog.lean").write_text("import LeanCondensedMatter\n", encoding="utf-8")
            audit = root / "theorems.json"
            audit.write_bytes(b'[{"name":"legacy","terminal":true}]')
            calls = []

            def run(command, **kwargs):
                mode = kwargs.get("env", {}).get("LCM_CATALOG_MODE")
                calls.append((command, mode))
                self.assertTrue(kwargs["check"])
                if mode == "declarations":
                    source = (root / command[-1]).read_text(encoding="utf-8")
                    self.assertIn("import LeanCondensedMatter.Unexported\n", source)
                    self.assertEqual(audit.read_bytes(), b'[{"name":"legacy","terminal":true}]')

            with patch("generate_declaration_catalog.ROOT", root), \
                 patch("generate_declaration_catalog.export_modules", return_value={"modules": [
                     {"name": "LeanCondensedMatter"}, {"name": "LeanCondensedMatter.Unexported"}]}), \
                 patch("generate_declaration_catalog.subprocess.run", side_effect=run):
                generate()
            self.assertEqual([mode for _, mode in calls], ["audit", None, "declarations"])
            self.assertEqual(calls[1][0], ["lake", "build", "+LeanCondensedMatter", "+LeanCondensedMatter.Unexported"])
            self.assertEqual(list((root / "scripts").iterdir()), [root / "scripts/TheoremCatalog.lean"])

    def test_presentation_cache_transitive_invalidation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            inventory = [
                {"name": "A", "sourceFile": "A.lean", "imports": []},
                {"name": "B", "sourceFile": "B.lean", "imports": ["A"]},
                {"name": "C", "sourceFile": "C.lean", "imports": ["B"]},
                {"name": "D", "sourceFile": "D.lean", "imports": []},
            ]
            for path in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                         "scripts/TheoremCatalog.lean", "scripts/generate_declaration_catalog.py",
                         "scripts/export_module_import_graph.py", "scripts/architecture_audit_common.py",
                         *(row["sourceFile"] for row in inventory)):
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(path, encoding="utf-8")
            first = module_fingerprints(inventory, root)
            self.assertEqual(first, module_fingerprints(list(reversed(inventory)), root))
            cache = root / "cache.json"
            presentation = {"version": 1, "conclusion": {"kind": "const", "name": "Nat"}}
            rows = [dict(name=name.lower(), module=name, structuredStatement=presentation)
                    for name in first]
            rows.append(dict(name="failed", module="D", structuredStatement=None))
            self.assertEqual(cached_presentations(cache, first), {})
            save_presentations(cache, first, rows)
            self.assertEqual(set(cached_presentations(cache, first)), {"a", "b", "c", "d"})
            (root / "A.lean").write_text("changed", encoding="utf-8")
            changed = module_fingerprints(inventory, root)
            self.assertEqual({name for name in first if first[name] != changed[name]}, {"A", "B", "C"})
            self.assertEqual(cached_presentations(cache, changed), {"d": presentation})
            (root / "lean-toolchain").write_text("changed", encoding="utf-8")
            self.assertEqual(cached_presentations(cache, module_fingerprints(inventory, root)), {})
            cache.write_text("not JSON", encoding="utf-8")
            self.assertEqual(cached_presentations(cache, first), {})

    def test_explorer_index_and_shards_round_trip(self):
        rows = fixture()
        rows[0]["structuredStatement"] = {"version": 1, "text": "∀ x, x = x"}
        rows[1]["structuredStatement"] = None
        rows[2]["module"] = "LeanCondensedMatter.Other"
        rows[2]["structuredStatement"] = {"version": 1, "text": "ℂ"}
        rows[3]["structuredStatement"] = None
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(rows, destination)
            index_path = destination / "declaration-index-v3.json"
            original = index_path.read_bytes()
            index = json.loads(original)
            self.assertEqual(index["version"], 3)
            self.assertEqual(len(index["modules"]), 2)
            self.assertTrue(all("structuredStatement" not in row
                                for row in index["declarations"]))
            shards = {}
            for module, path in index["modules"].items():
                payload = (destination / path).read_bytes()
                self.assertEqual(Path(path).stem, sha256(payload).hexdigest())
                shards[module] = json.loads(payload)
            rebuilt = {row["name"]: shards.get(index["moduleNames"][row["module"]], {}).get(row["name"])
                       for row in index["declarations"]}
            self.assertEqual(rebuilt, {row["name"]: row["structuredStatement"] for row in rows})
            export_explorer_data(rows, destination)
            self.assertEqual(index_path.read_bytes(), original)

    def test_compact_explorer_index_preserves_visible_graph(self):
        rows = fixture()
        rows[0].update(compiledConsumers=["b", "External.consumer"], directWrapperOf="c",
                       axioms=[], terminal=True, docString="documentation",
                       externalAxioms=["unused"], structuredStatement={"version": 1})
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(list(reversed(rows)), destination)
            data = json.loads((destination / "declaration-index-v3.json").read_bytes())
            self.assertEqual(data["version"], 3)
            self.assertEqual(data["moduleNames"], ["LeanCondensedMatter.Fixture"])
            first = data["declarations"][0]
            self.assertEqual(first["name"], "a")
            self.assertEqual(first["module"], 0)
            self.assertEqual(first["typeDependencies"], [1])
            self.assertEqual(first["valueDependencies"], [2])
            self.assertEqual(first["compiledConsumers"], [1, "External.consumer"])
            self.assertEqual(first["directWrapperOf"], 2)
            self.assertEqual(first["axioms"], [])
            self.assertTrue(first["terminal"])
            self.assertEqual(first["docString"], "documentation")
            for key in ("dependencies", "dependents", "externalAxioms",
                        "sourceFile", "structuredStatement", "statement", "projection"):
                self.assertNotIn(key, first)
            self.assertIn("LeanCondensedMatter.Fixture", data["modules"])

    def test_original_statements_are_deferred_in_v3(self):
        rows = fixture()
        rows[0]["statement"] = "∀ x, x = x"
        rows[0]["structuredStatement"] = {"version": 1}
        rows[2]["module"] = "LeanCondensedMatter.Other"
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(rows, destination)
            path = destination / "declaration-index-v3.json"
            original = path.read_bytes()
            data = json.loads(original)
            self.assertEqual(data["version"], 3)
            self.assertTrue(all("statement" not in row for row in data["declarations"]))
            self.assertEqual(set(data["statementModules"]), {row["module"] for row in rows})
            for module, shard in data["statementModules"].items():
                payload = (destination / shard).read_bytes()
                self.assertEqual(Path(shard).stem, sha256(payload).hexdigest())
                self.assertEqual(json.loads(payload), {row["name"]: row["statement"]
                                                      for row in rows if row["module"] == module})
            self.assertEqual(len(data["modules"]), 1)
            export_explorer_data(list(reversed(rows)), destination)
            self.assertEqual(path.read_bytes(), original)

    def test_root_module_summary_aggregates_without_declaration_names(self):
        rows = fixture()
        rows[0].update(axioms=[], generated=False)
        rows[1]["generated"] = True
        rows[2].update(module="LeanCondensedMatter.Other.Child", axioms=["sorryAx"])
        rows[3]["module"] = "LeanCondensedMatter.Other"
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(rows, destination)
            summary = json.loads((destination / "module-summary.json").read_bytes())
            self.assertEqual(summary["version"], 1)
            path = summary["directoryPath"]
            payload = (destination / path).read_bytes()
            self.assertEqual(Path(path).stem, sha256(payload).hexdigest())
            directory = json.loads(payload)
            self.assertEqual({row[0] for row in directory["entries"]}, {row["name"] for row in rows})
            self.assertTrue(all(len(row) == 4 for row in directory["entries"]))
            for group in summary["groups"]:
                path = group.pop("path")
                payload = (destination / path).read_bytes()
                self.assertEqual(Path(path).stem, sha256(payload).hexdigest())
                region = json.loads(payload)
                self.assertEqual(region["region"], group["module"])
                self.assertTrue(all(region["moduleNames"][row["module"]].startswith(group["module"])
                                    for row in region["declarations"]))
                by_name = {region["names"][row["name"]]: row for row in region["declarations"]}
                expected = {row["name"]: row for row in rows
                            if row["module"].startswith(group["module"])}
                self.assertEqual(set(by_name), set(expected))
                for name, row in by_name.items():
                    for key in ("typeDependencies", "valueDependencies", "dependents"):
                        self.assertEqual([region["names"][i] for i in row.get(key, [])],
                                         expected[name][key])
                    self.assertNotIn("statement", row)
            self.assertEqual(summary["groups"], [
                {"module": "LeanCondensedMatter.Fixture", "counts": [
                    {"kind": "def", "generated": True, "total": 1, "proved": 0, "missingAxiomData": 0},
                    {"kind": "theorem", "generated": False, "total": 1, "proved": 1, "missingAxiomData": 0},
                ]},
                {"module": "LeanCondensedMatter.Other", "counts": [
                    {"kind": "def", "generated": False, "total": 1, "proved": 0, "missingAxiomData": 0},
                    {"kind": "theorem", "generated": False, "total": 1, "proved": 0, "missingAxiomData": 0},
                ]},
            ])

    def test_search_index_contains_only_search_fields(self):
        rows = fixture()
        rows[0].update(docString="nonlocal response", generated=True, axioms=[])
        rows[1]["module"] = "LeanCondensedMatter.Other"
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(rows, destination)
            path = destination / "declaration-search.json"
            original = path.read_bytes()
            search = json.loads(original)
            self.assertEqual(search, {
                "version": 1,
                "moduleNames": ["LeanCondensedMatter.Fixture", "LeanCondensedMatter.Other"],
                "entries": [
                    ["a", 0, "theorem", True, "nonlocal response"],
                    ["b", 1, "def", False],
                    ["c", 0, "theorem", False],
                    ["d", 0, "def", False],
                ],
            })
            export_explorer_data(list(reversed(rows)), destination)
            self.assertEqual(path.read_bytes(), original)

    def test_completed_catalog_checks_exact_names_and_owners(self):
        document = (
            "| Target | Track | Lean declaration(s) | Source |\n"
            "|---|---|---|---|\n"
            "| Result | A | `a`, `b` | `LeanCondensedMatter/Fixture.lean` |\n"
        )
        rows = fixture()
        validate_completed_catalog(document, rows)
        for bad in [
            document.replace("`a`", "`missing`"),
            document.replace("Fixture.lean", "Old.lean"),
            document.replace("`a`, `b`", "`a`, `a`"),
            document.replace("`a`, `b`", ""),
            document.replace("`LeanCondensedMatter/Fixture.lean`", ""),
            document.replace("`LeanCondensedMatter/Fixture.lean`",
                             "`LeanCondensedMatter/Fixture.lean`, `Extra.lean`"),
        ]:
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                validate_completed_catalog(bad, rows)
        rows[0]["generated"] = True
        with self.assertRaises(AssertionError):
            validate_completed_catalog(document, rows)

    def test_retained_catalog_names_match_compiled_kind_and_mentions(self):
        document = (
            "## Retained declarations\n"
            "- `a` — retained proof\n"
            "- `c`\n  — explanation wrapped onto the next line\n"
            "## Other retained API contracts (outside theorem audit)\n"
            "- **`b`** — a public definition\n"
            "- **`p`** — a proof-valued structure field\n"
        )
        rows = fixture()
        rows.append(dict(rows[2], name="p", projection=True, typeDependencies=[],
                         valueDependencies=[], dependencies=[], dependents=[]))
        theorems = [{"name": "a", "retainedMention": True},
                    {"name": "c", "retainedMention": True}]
        validate_retained_catalog(document, rows, theorems)

        for bad in [
            document.replace("- `a` —", "- `missing` —"),
            document.replace("- `a` —", "- `b` —"),
            document.replace("- **`b`**", "- **`c`**"),
            document.replace("- **`p`**", "- **`a`**"),
            document.replace("- `a` —", "- `p` —"),
            document + "- **`b`** — duplicated\n",
            document.replace("- `c`", "- `a`"),
        ]:
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                validate_retained_catalog(bad, rows, theorems)
        rows[-1]["projection"] = False
        with self.assertRaises(AssertionError):
            validate_retained_catalog(document, rows, theorems)
        rows[-1]["projection"] = True
        with self.assertRaises(AssertionError):
            validate_retained_catalog(document, rows,
                                      [{"name": "a", "retainedMention": True},
                                       {"name": "c", "retainedMention": False}])

    def test_all_four_dependency_directions(self):
        validate(fixture(), [])

    def test_rejects_dangling_and_asymmetric_edges(self):
        for key in ("dependencies", "dependents", "typeDependencies"):
            rows = fixture()
            rows[0][key] = ["missing"]
            with self.assertRaises(AssertionError):
                validate(rows, [])

    def test_audit_attributes_are_preserved(self):
        rows = fixture()
        rows[0]["terminal"] = True
        audit = dict(name="a", kind="theorem", terminal=True,
                     dependencies=["c"], dependents=[])
        validate(rows, [audit])
        changed = copy.deepcopy(rows)
        changed[0]["terminal"] = False
        with self.assertRaises(AssertionError):
            validate(changed, [audit])


if __name__ == "__main__":
    unittest.main()
