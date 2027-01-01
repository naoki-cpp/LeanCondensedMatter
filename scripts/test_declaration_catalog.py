import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from check_declaration_catalog import (
    validate, validate_completed_catalog, validate_provenance, validate_retained_catalog,
)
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
    def test_generated_cycle_stops_at_source_boundary(self):
        rows = fixture()
        a, b, c, d = rows
        b["generated"] = d["generated"] = True
        a["valueDependencies"] = ["b"]
        c["valueDependencies"] = ["a"]
        d["valueDependencies"] = ["a", "b", "c"]
        for row in rows:
            row["dependencies"] = sorted(set(row["typeDependencies"] + row["valueDependencies"]))
        for row in rows:
            row["dependents"] = [r["name"] for r in rows if row["name"] in r["dependencies"]]
        validate(rows, [dict(name="a", dependencies=["c"])])
        with self.assertRaisesRegex(AssertionError, "source dependencies"):
            validate(rows, [dict(name="a", dependencies=[])])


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

    def test_region_indexes_and_statement_shards_round_trip(self):
        rows = fixture()
        rows[0].update(statement="∀ x, x = x", structuredStatement={"version": 1},
                       compiledConsumers=["b", "External.consumer"], directWrapperOf="c",
                       axioms=[], terminal=True, docString="documentation",
                       externalAxioms=["unused"])
        rows[2].update(module="LeanCondensedMatter.Other", sourceFile="LeanCondensedMatter/Other.lean",
                       structuredStatement={"version": 1})
        with tempfile.TemporaryDirectory() as directory:
            destination = Path(directory)
            export_explorer_data(rows, destination, source_commit="a" * 40)
            summary_path = destination / "module-summary.json"
            all_bytes = {path.relative_to(destination): path.read_bytes()
                         for path in destination.rglob("*.json")}
            for path, data in all_bytes.items():
                if path.parent != Path("."):
                    self.assertEqual(path.stem, sha256(data).hexdigest())
            summary = json.loads(all_bytes[Path("module-summary.json")])
            self.assertEqual(summary["sourceCommit"], "a" * 40)
            rebuilt = {}
            for group in summary["groups"]:
                region = json.loads((destination / group["path"]).read_bytes())
                for row in region["declarations"]:
                    name = region["names"][row["name"]]
                    module = region["moduleNames"][row["module"]]
                    raw = json.loads((destination / region["statementModules"][module]).read_bytes())
                    structured_path = region["modules"].get(module)
                    structured = (json.loads((destination / structured_path).read_bytes())
                                  if structured_path else {})
                    rebuilt[name] = (row, raw[name], structured.get(name))
                    self.assertNotIn("sourceFile", row)
                    self.assertNotIn("statement", row)
                    self.assertNotIn("structuredStatement", row)
                    self.assertNotIn("externalAxioms", row)
                if group["module"] == "LeanCondensedMatter.Fixture":
                    first = region["declarations"][0]
                    self.assertEqual([region["names"][i] for i in first["compiledConsumers"]],
                                     ["b", "External.consumer"])
                    self.assertEqual(region["names"][first["directWrapperOf"]], "c")
                    self.assertEqual(first["axioms"], [])
                    self.assertTrue(first["terminal"])
                    self.assertEqual(first["docString"], "documentation")
            self.assertEqual(set(rebuilt), {row["name"] for row in rows})
            for row in rows:
                self.assertEqual(rebuilt[row["name"]][1:],
                                 (row["statement"], row.get("structuredStatement")))
            export_explorer_data(list(reversed(rows)), destination, source_commit="a" * 40)
            self.assertEqual({path.relative_to(destination): path.read_bytes()
                              for path in destination.rglob("*.json")}, all_bytes)
            export_explorer_data(rows, destination, source_commit="b" * 40)
            self.assertEqual(json.loads(summary_path.read_bytes()), dict(summary, sourceCommit="b" * 40))
            with self.assertRaisesRegex(ValueError, "source commit"):
                export_explorer_data(rows, destination, source_commit="main")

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

    def test_completed_legacy_names_do_not_bypass_graph_integrity(self):
        doc = ("| Target | Track | Lean declaration(s) | Source |\n|---|---|---|---|\n"
               "| result | A | `shared` | `LeanCondensedMatter/Fixture.lean` |\n")
        a, b = (dict(fixture()[0], name=f"{ns}.shared") for ns in ["A", "B"])
        flags = [{"name": a["name"], "terminal": True, "completedMention": True},
                 {"name": b["name"], "terminal": True, "completedMention": False}]
        validate_completed_catalog(doc, [a], flags[:1])
        validate_completed_catalog(doc.replace("`shared`", "`A.shared`"), [b, a], flags)
        for token, status in [("shared", "ambiguous"), ("Old.shared", "missing")]:
            with self.assertRaises(AssertionError) as error:
                validate_completed_catalog(doc.replace("shared", token), [b, a])
            self.assertEqual(error.exception.args[0], (status, token, ["A.shared", "B.shared"]))
        with self.assertRaisesRegex(AssertionError, "completedMention disagrees"):
            validate_completed_catalog(doc, [a], [dict(flags[0], completedMention=False)])

    @unittest.skipUnless(shutil.which("lean"), "compiled disposition fixture needs Lean")
    def test_dispositions_from_compiled_catalog_through_explorer(self):
        repo = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shutil.copy(repo / "lean-toolchain", root)
            shutil.copy(repo / "scripts/TheoremCatalog.lean", root)
            (root / "LeanCondensedMatter.lean").write_text(
                "theorem A.shared : True := trivial\ntheorem B.shared : True := trivial\n"
                "theorem A.only : True := trivial\ntheorem A.exact : True := trivial\n"
                "theorem A.exactSuffix : True := trivial\n"
                "theorem rootResult : True := trivial\ntheorem A.rootResult : True := trivial\n"
                "theorem A.baseCase : True := trivial\n"
                "theorem A.recursive : ∀ m n : Nat, True\n"
                "  | 0, _ => A.baseCase\n"
                "  | _ + 1, 0 => A.baseCase\n"
                "  | m + 1, n + 1 => And.left (And.intro (A.recursive m (n + 1)) "
                "(A.recursive (m + 1) n))\n"
                "theorem A.caller : True := A.recursive 1 1\n"
                "def A.value : Nat := 1\n", encoding="utf-8")
            env = {**os.environ, "LEAN_PATH": str(root), "LCM_CATALOG_MODE": ""}
            def run(*args):
                subprocess.run(["lean", *args], cwd=root, env=env, check=True)
            run("-o", "LeanCondensedMatter.olean", "LeanCondensedMatter.lean")
            docs = root / "docs"
            docs.mkdir()
            completed = ("Prose: `A.exact`.\n"
                "| Target | Track | Lean declaration(s) | Source |\n|---|---|---|---|\n"
                "| `B.shared` | C | `A.exactSuffix`, `shared`, `only`, `rootResult`, "
                "`Old.only`, `gone`, `A.value` | `LeanCondensedMatter.lean` |\n")
            retained = ("- `B.shared`\n## Retained declarations\n- `shared`\n"
                "- `A.exact` — compare `B.shared`\n- `absent`\n"
                "## Other retained API contracts (outside theorem audit)\n- **`A.value`** — data\n")
            (docs / "completed.md").write_text(completed, encoding="utf-8")
            (docs / "theorem-catalog-retained.md").write_text(retained, encoding="utf-8")
            run("TheoremCatalog.lean")
            directory = docs / "generated"
            rows = json.loads((directory / "theorems.json").read_text())
            declarations = json.loads((directory / "declarations.json").read_text())
            validate(declarations, rows)
            expected = {"A.exactSuffix", "A.only", "rootResult"}
            for row in rows:
                self.assertEqual(row["completedMention"], row["name"] in expected)
                self.assertEqual(row["retainedMention"], row["name"] == "A.exact")
                self.assertEqual(row["retainedRationale"],
                                 "compare `B.shared`" if row["name"] == "A.exact" else None)
                if row["completedMention"] or row["retainedMention"]:
                    self.assertNotIn("terminal", row["reviewQueues"])
            self.assertEqual({row["name"] for row in rows}, expected | {
                "A.exact", "A.rootResult", "A.shared", "B.shared",
                "A.baseCase", "A.recursive", "A.caller"})
            audit = {row["name"]: row for row in rows}
            self.assertEqual(audit["A.recursive"]["dependencies"], ["A.baseCase"])
            self.assertEqual(audit["A.baseCase"]["compiledConsumers"], ["A.recursive"])
            self.assertNotIn("priorityTerminal", audit["A.baseCase"]["reviewQueues"])
            self.assertEqual(audit["A.caller"]["dependencies"], ["A.recursive"])
            report = (directory / "theorems.md").read_text()
            self.assertEqual(report.count("- `shared` — ambiguous; candidates: `A.shared`, `B.shared`"), 2)
            self.assertIn("- `Old.only` — missing; candidates: `A.only`", report)
            self.assertIn("- `gone` — missing; candidates: none", report)
            self.assertIn("- `absent` — missing; candidates: none", report)
            queue = report.split("## Full terminal theorem review queue\n\n")[1].split("\n\n")[0]
            self.assertIn("- `A.shared`", queue)
            self.assertIn("- `B.shared`", queue)
            self.assertNotIn("- `A.exact`", queue)
            # The graph shards consumed by graph.js must carry exactly the audit flags.
            destination = root / "explorer"
            export_explorer_data(declarations, destination)
            flags = {}
            for path in (destination / "declaration-regions").glob("*.json"):
                region = json.loads(path.read_text())
                for row in region["declarations"]:
                    if "completedMention" in row:
                        flags[region["names"][row["name"]]] = (row["completedMention"],
                                                              row["retainedMention"])
            self.assertEqual(flags, {r["name"]: (r["completedMention"], r["retainedMention"])
                                     for r in rows})

    @unittest.skipUnless(shutil.which("lean"), "compiled provenance fixture needs Lean")
    def test_compiled_provenance_crosses_module_boundaries(self):
        repo = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for path in ["lean-toolchain", "scripts/TheoremCatalog.lean", "scripts/CheckNoSorry.lean"]:
                shutil.copy(repo / path, root)
            (root / "LeanCondensedMatter").mkdir()
            (root / "docs").mkdir()
            (root / "docs" / "completed.md").write_text("")
            (root / "docs" / "theorem-catalog-retained.md").write_text("")
            files = {
                # Similar prefix is deliberately not an owning LeanCondensedMatter module.
                "LeanCondensedMatterExternal.lean": "axiom ProofOrigin.external : Nat\n",
                "LeanCondensedMatter/ProvenanceWitness.lean": (
                    "axiom ProofOrigin.project : Nat\n"
                    "noncomputable def ProofOrigin.seed : Nat := ProofOrigin.project\n"
                ),
                "LeanCondensedMatter.lean": """
import LeanCondensedMatterExternal
import LeanCondensedMatter.ProvenanceWitness
noncomputable def inherited : Nat := ProofOrigin.seed + ProofOrigin.external
theorem transit : inherited = inherited := rfl
theorem standard (p q : Prop) (h : p ↔ q) : p = q := propext h
/-- Physical hypothesis `needed`: Explicit fixture annotation only. -/
theorem proofUse (p : Prop) (needed : p) (_ignored : True) : p := needed
theorem positional (p : Prop) (hp : p) (_later : hp = hp) : True := trivial
theorem eta : True → True := id
theorem placeholder : True := sorryAx True false
""",
            }
            env = {**os.environ, "LEAN_PATH": str(root), "LCM_CATALOG_MODE": ""}
            for path, source in files.items():
                (root / path).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-o", path.replace(".lean", ".olean"), path],
                               cwd=root, env=env, check=True)
            def collect(mode):
                subprocess.run(["lean", "TheoremCatalog.lean"], cwd=root,
                               env={**env, "LCM_CATALOG_MODE": mode}, check=True)
            collect("audit")
            collect("declarations")
            directory = root / "docs" / "generated"
            paths = [directory / "declarations.json", directory / "theorems.json"]
            old = [path.read_bytes() for path in paths]
            declarations, theorems = map(json.loads, old)
            validate(declarations, theorems)
            validate_provenance(declarations, theorems)
            rows = {row["name"]: row for row in declarations}
            for name in ("inherited", "transit"):
                self.assertEqual(rows[name]["projectAxioms"], ["ProofOrigin.project"])
                self.assertEqual(rows[name]["externalAxioms"], ["ProofOrigin.external"])
            self.assertEqual(rows["ProofOrigin.project"]["projectAxioms"], ["ProofOrigin.project"])
            self.assertEqual(rows["standard"]["standardAxioms"], ["propext"])
            self.assertEqual(rows["placeholder"]["sorryAxioms"], ["sorryAx"])
            self.assertEqual(rows["proofUse"]["axioms"], [])
            hypotheses = rows["proofUse"]["hypotheses"]
            self.assertEqual([h["index"] for h in hypotheses], [1, 2])
            self.assertEqual([h["usedByProof"] for h in hypotheses], [True, False])
            self.assertEqual([h["physicalAnnotation"] for h in hypotheses],
                             ["Explicit fixture annotation only.", None])
            self.assertTrue(rows["positional"]["hypotheses"][0]["usedByType"])
            self.assertFalse(rows["positional"]["hypotheses"][0]["usedByProof"])
            self.assertIsNone(rows["eta"]["hypotheses"][0]["usedByProof"])

            # Exercise the actual Explorer publication projection of compiled rows.
            destination = root / "explorer"
            # Some generated declarations have no renderable structured type.
            rows["inherited"]["structuredStatement"] = None
            export_explorer_data(declarations, destination)
            summary = json.loads((destination / "module-summary.json").read_text())
            region = json.loads((destination / summary["groups"][0]["path"]).read_text())
            module_path = destination / region["modules"]["LeanCondensedMatter"]
            self.assertEqual(module_path.stem, sha256(module_path.read_bytes()).hexdigest())
            details = json.loads(module_path.read_text())
            self.assertEqual(details["inherited"], {"provenance": {"kernelAxioms": {
                "projectAxioms": ["ProofOrigin.project"], "externalAxioms": ["ProofOrigin.external"],
            }}})
            self.assertEqual(details["standard"]["provenance"]["kernelAxioms"], {
                "standardAxioms": ["propext"],
            })
            self.assertEqual(details["placeholder"]["provenance"]["kernelAxioms"], {
                "sorryAxioms": ["sorryAx"],
            })
            self.assertEqual(details["proofUse"]["provenance"], {
                "kernelAxioms": {}, "hypotheses": hypotheses,
            })
            self.assertIsNone(details["eta"]["provenance"]["hypotheses"][0]["usedByProof"])
            self.assertEqual(details["proofUse"]["version"], 1)
            self.assertTrue(all("provenance" not in row for row in region["declarations"]))
            # The separate hard gate still rejects a stored proof with sorryAx.
            rejection = subprocess.run(["lean", "CheckNoSorry.lean"], cwd=root, env=env,
                                       capture_output=True, text=True)
            self.assertNotEqual(rejection.returncode, 0)
            self.assertIn("placeholder depends on sorryAx", rejection.stdout + rejection.stderr)
            collect("audit")
            collect("declarations")
            self.assertEqual([path.read_bytes() for path in paths], old)

    @unittest.skipUnless(shutil.which("lean"), "semantic review fixture needs Lean")
    def test_compiled_review_evidence_and_consumers_share_one_explorer_snapshot(self):
        repo = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for path in ["lean-toolchain", "scripts/TheoremCatalog.lean", "scripts/TheoremReplacementAudit.lean"]:
                shutil.copy(repo / path, root)
            (root / "LeanCondensedMatter").mkdir()
            (root / "docs").mkdir()
            (root / "docs" / "completed.md").write_text("")
            (root / "docs" / "theorem-catalog-retained.md").write_text(
                "## Retained declarations\n- `retainedFixed`\n"
                "  — Deliberate independent API; compare `broad`.\n"
                "  Keep the specialized statement for users.\n")
            (root / "LeanCondensedMatter" / "ReviewBase.lean").write_text(
                "theorem broad (x : Nat) : x = x := rfl\n")
            (root / "LeanCondensedMatter.lean").write_text("""
import LeanCondensedMatter.ReviewBase
set_option linter.defProp false
theorem alias (x : Nat) : x = x := broad x
theorem fixed : (2 : Nat) = 2 := Eq.trans (broad 2) rfl
theorem retainedFixed : (3 : Nat) = 3 := Eq.trans (broad 3) rfl
def proofDef : (0 : Nat) = 0 := broad 0
opaque proofOpaque : (1 : Nat) = 1 := broad 1
theorem narrow (x : Nat) : x = x := rfl
def onlyConsumer : (4 : Nat) = 4 := narrow 4
theorem chainStart (x : Nat) : x = x := rfl
theorem chainMiddle : (5 : Nat) = 5 := chainStart 5
opaque chainEnd : (5 : Nat) = 5 := chainMiddle
""")
            env = {**os.environ, "LEAN_PATH": str(root), "LCM_CATALOG_MODE": ""}
            def lean(*args):
                subprocess.run(["lean", *args], cwd=root, env=env, check=True)
            for f in ["LeanCondensedMatter/ReviewBase", "LeanCondensedMatter"]:
                lean("-o", f + ".olean", f + ".lean")
            lean("TheoremCatalog.lean")
            lean("TheoremReplacementAudit.lean")
            subprocess.run([sys.executable, repo / "scripts/merge_theorem_replacements.py"],
                           cwd=root, check=True)

            generated = root / "docs" / "generated"
            declarations = json.loads((generated / "declarations.json").read_text())
            theorems = json.loads((generated / "theorems.json").read_text())
            validate(declarations, theorems)
            canonical = {row["name"]: row for row in theorems}
            self.assertIn("crossModuleWrapper", canonical["alias"]["reviewQueues"])
            self.assertIn("terminal", canonical["fixed"]["reviewQueues"])
            self.assertIn("replacement", canonical["fixed"]["reviewQueues"])
            self.assertIn("publicSingleConsumer", canonical["narrow"]["reviewQueues"])
            self.assertEqual(canonical["retainedFixed"]["reviewQueues"], ["retainedReaudit"])
            rationale = "Deliberate independent API; compare `broad`. Keep the specialized statement for users."
            self.assertEqual(canonical["retainedFixed"]["retainedRationale"], rationale)
            self.assertIsNone(canonical["broad"]["retainedRationale"])
            chain = ["chainStart", "chainMiddle", "chainEnd"]
            self.assertEqual(canonical["chainStart"]["singleConsumerChain"], chain)
            self.assertIn("consumerChain", canonical["chainStart"]["reviewQueues"])
            self.assertEqual(canonical["chainMiddle"]["singleConsumerChain"], [])
            report = (generated / "theorems.md").read_text()
            self.assertIn("Retained rationale: " + rationale, report)
            self.assertIn("- `chainStart` → `chainMiddle` → `chainEnd`", report)
            self.assertIn({"name": "broad", "relation": "definitional", "scope": "project",
                           "module": "LeanCondensedMatter.ReviewBase", "evidence": "proofDependency"},
                          canonical["alias"]["reviewFindings"])
            self.assertIn({"name": "broad", "relation": "specialization", "scope": "project",
                           "module": "LeanCondensedMatter.ReviewBase", "evidence": "proofDependency"},
                          canonical["fixed"]["reviewFindings"])
            self.assertTrue(canonical["retainedFixed"]["reviewFindings"])

            destination = root / "explorer"
            export_explorer_data(declarations, destination)
            if shutil.which("node"):
                subprocess.run(
                    ["node", "--test", "--test-name-pattern=browses a compiled audit",
                     "docs-site/tests/review-queue.test.mjs"],
                    cwd=repo, env={**os.environ, "LCM_COMPILED_REVIEW_EXPLORER": str(destination)},
                    check=True,
                )
            overview = json.loads((destination / "module-summary.json").read_text())
            directory = json.loads((destination / overview["directoryPath"]).read_text())
            self.assertEqual({row[0]: row[2] for row in directory["entries"]}["proofDef"], "def")
            self.assertEqual({row[0]: row[2] for row in directory["entries"]}["proofOpaque"], "opaque")
            for group in overview["groups"]:
                region = json.loads((destination / group["path"]).read_text())
                for row in region["declarations"]:
                    name = region["names"][row["name"]]
                    if name not in canonical:
                        continue
                    self.assertEqual(row.get("reviewQueues", []), canonical[name]["reviewQueues"])
                    if name == "broad":
                        consumers = [region["names"][i] for i in row["compiledConsumers"]]
                        self.assertTrue({"proofDef", "proofOpaque"} <= set(consumers))
                    module = region["moduleNames"][row["module"]]
                    details = json.loads((destination / region["modules"][module]).read_text())
                    self.assertEqual(details[name].get("reviewFindings", []), canonical[name]["reviewFindings"])
                    self.assertEqual(details[name].get("retainedRationale"), canonical[name]["retainedRationale"])
                    self.assertEqual(details[name].get("singleConsumerChain", []),
                                     canonical[name]["singleConsumerChain"])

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

    def test_replacement_queue_reruns_only_replace_the_generated_section(self):
        script = Path(__file__).with_name("merge_theorem_replacements.py").resolve()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            output = root / "docs/generated"
            output.mkdir(parents=True)
            catalog = output / "theorems.json"
            audit = output / "theorem-replacements.json"
            report = output / "theorems.md"
            base = b"# Theorem catalog\n\nOriginal findings.\n"
            report.write_bytes(base)
            catalog.write_text(json.dumps([
                {"name": "A", "directWrapperOf": "B"},
                {"name": "B", "retainedMention": True},
            ]), encoding="utf-8")
            findings = [
                {"target": "A", "definitionallyEquivalentTo": ["B", "B"],
                 "replacementCandidates": [{"name": "B"}],
                 "mathlibReplacementCandidates": [{"name": "Mathlib.a", "module": "Mathlib.Fixture"}]},
                {"target": "B", "definitionallyEquivalentTo": ["A"],
                 "mathlibDefinitionallyEquivalentTo": ["Mathlib.b"]},
            ]
            audit.write_text(json.dumps(findings), encoding="utf-8")

            def merge():
                return subprocess.check_output([sys.executable, str(script)], cwd=root)

            stats = merge()
            first = (catalog.read_bytes(), report.read_bytes())
            self.assertTrue(first[1].startswith(base))
            self.assertIn(b"1 project defeq targets; 0 project replacement targets; 0 Mathlib defeq targets", stats)
            self.assertIn(b"1 Mathlib replacement targets", stats)
            self.assertEqual(merge(), stats)
            self.assertEqual((catalog.read_bytes(), report.read_bytes()), first)

            findings[0].pop("mathlibReplacementCandidates")
            audit.write_text(json.dumps(findings), encoding="utf-8")
            self.assertIn(b"0 Mathlib replacement targets", merge())
            text = report.read_bytes()
            self.assertTrue(text.startswith(base))
            self.assertEqual(text.count(b"## Proof-guided theorem replacement review queue"), 1)
            self.assertNotIn(b"Mathlib.Fixture", text)

    def test_all_four_dependency_directions(self):
        validate(fixture(), [])

    def test_rejects_dangling_and_asymmetric_edges(self):
        for key in ("dependencies", "dependents", "typeDependencies"):
            rows = fixture()
            rows[0][key] = ["missing"]
            with self.assertRaises(AssertionError):
                validate(rows, [])

    def test_consumer_lists_are_exact_sorted_transpose(self):
        for consumers in ([], ["a", "c"], ["b", "b", "c"], ["c", "b"]):
            rows = fixture()
            rows[3]["dependents"] = consumers  # True consumers of d are b and c.
            with self.subTest(consumers=consumers), self.assertRaisesRegex(AssertionError, "compiled consumers"):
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
