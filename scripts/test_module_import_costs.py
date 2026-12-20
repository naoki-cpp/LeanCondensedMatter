"""Regression checks for source imports and dependency-footprint accounting."""

from __future__ import annotations

import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from architecture_audit_common import check_direct_import_hygiene, lean_imports, numbered_imports
from check_source_contracts import check_import_contracts, validate_spec
from export_module_import_graph import (
    import_overlap_candidates, is_import_only_umbrella, project_import_footprint,
    umbrella_consumer_candidates,
)


def entry(name: str, imports: list[str], external_count: int = 0) -> dict[str, object]:
    return {
        "name": name,
        "imports": imports,
        "sourceFile": name.replace(".", "/") + ".lean",
        "externalImportCount": external_count,
    }


class ImportFootprintTests(unittest.TestCase):
    def setUp(self) -> None:
        # A diamond: Root reaches Shared through both A and B, but Shared is
        # counted only once. Leaf is deliberately independent of the root.
        self.modules = [
            entry("L.Root", ["L.A", "L.B"], 1),
            entry("L.A", ["L.Shared"], 2),
            entry("L.B", ["L.Shared"], 3),
            entry("L.Shared", [], 4),
            entry("L.Leaf", [], 5),
        ]

    def test_diamond_counts_distinct_project_modules(self) -> None:
        self.assertEqual(
            project_import_footprint(self.modules, "L.Root"),
            {
                "directProjectImports": 2,
                "projectModules": 4,
                "externalDirectImportEdges": 10,
            },
        )

    def test_focused_entry_is_not_merged_with_baseline(self) -> None:
        self.assertEqual(
            project_import_footprint(self.modules, "L.A"),
            {
                "directProjectImports": 1,
                "projectModules": 2,
                "externalDirectImportEdges": 6,
            },
        )
        self.assertEqual(
            project_import_footprint(self.modules, "L.Leaf"),
            {
                "directProjectImports": 0,
                "projectModules": 1,
                "externalDirectImportEdges": 5,
            },
        )

    def test_unknown_root_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "unknown project module"):
            project_import_footprint(self.modules, "L.Unknown")

    def test_missing_imported_module_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "missing imported project module"):
            project_import_footprint([entry("L.Root", ["L.Missing"])], "L.Root")

    def test_visited_set_guards_against_graph_cycle(self) -> None:
        graph = [entry("L.A", ["L.B"]), entry("L.B", ["L.A"])]
        self.assertEqual(project_import_footprint(graph, "L.A")["projectModules"], 2)

    def test_overlap_stays_advisory_with_an_omitted_module(self) -> None:
        graph = [entry("L.Root", ["L.A", "L.Missing"]), entry("L.A", ["L.Missing"])]
        self.assertEqual(import_overlap_candidates(graph), [("L/Root.lean", "L.Missing", "L.A")])
        with self.assertRaisesRegex(ValueError, "missing imported project module: L.Missing"):
            project_import_footprint(graph, "L.Root")

    def test_overlap_source_scope_keeps_witnesses_outside_the_scope(self) -> None:
        modules = [
            entry("L.Math.Focused", ["L.Bridge", "L.Shared"]),
            entry("L.Other", ["L.Bridge", "L.Shared"]),
            entry("L.Bridge", ["L.Shared"]),
            entry("L.Shared", []),
        ]
        expected = ("L/Math/Focused.lean", "L.Shared", "L.Bridge")
        self.assertEqual(import_overlap_candidates(modules, source_prefix="L/Math/"), [expected])
        self.assertEqual(import_overlap_candidates(modules, source_prefix="L/Math/Absent"), [])
        self.assertEqual(len(import_overlap_candidates(modules)), 2)

    def test_umbrella_classified_once_and_not_reported_as_a_consumer(self) -> None:
        modules = [entry("L.All", ["L.Core"]), entry("L.Core", []), entry("L.Use", ["L.All"])]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for module in modules:
                source = root / module["sourceFile"]
                source.parent.mkdir(exist_ok=True)
                source.write_text("import L.Core\n" if module["name"] == "L.All" else "def m := 0\n",
                                  encoding="utf-8")
            (root / "L/All").mkdir()
            with patch("export_module_import_graph.ROOT", root), patch(
                "export_module_import_graph.is_import_only_umbrella", wraps=is_import_only_umbrella,
            ) as classify:
                self.assertEqual(umbrella_consumer_candidates(modules), [("L/Use.lean", "L.All", "L/All.lean")])
                self.assertEqual(classify.call_count, len(modules))


class ImportHeaderTests(unittest.TestCase):
    def check_source(self, source):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            package = root / "LeanCondensedMatter"
            package.mkdir()
            (package / "Dependency.lean").touch()
            path = package / "Example.lean"
            path.write_text(source, encoding="utf-8")
            diagnostics = []
            check_direct_import_hygiene(diagnostics, root=root, source_root=package)
            return lean_imports(path), list(numbered_imports(path)), diagnostics

    def test_declaration_body_is_not_an_import_source(self):
        names, lines, diagnostics = self.check_source(
            'module\npublic import LeanCondensedMatter.Dependency\n'
            'private def tutorial : String := r#"\n'
            'import LeanCondensedMatter.NotAnImport\n"#\n'
            '#eval "a public import example"\n'
        )
        self.assertEqual(names, ("LeanCondensedMatter.Dependency",))
        self.assertEqual(lines, [(2, "LeanCondensedMatter.Dependency")])
        self.assertEqual(diagnostics, [])

    def test_legacy_header_after_nested_comments(self):
        names, lines, diagnostics = self.check_source(
            '/- /- nested -/\nimport LeanCondensedMatter.NotAnImport\n-/\n'
            'import LeanCondensedMatter.Dependency -- comment\n'
            'set_option pp.universes true\n'
        )
        self.assertEqual(names, ("LeanCondensedMatter.Dependency",))
        self.assertEqual(lines, [(4, "LeanCondensedMatter.Dependency")])
        self.assertEqual(diagnostics, [])

    def test_import_modifiers_and_prelude(self):
        names, lines, diagnostics = self.check_source(
            'module\nprelude\npublic meta import LeanCondensedMatter.Dependency\n'
            'import all LeanCondensedMatter.Dependency\npublic section\n'
        )
        self.assertEqual(names, ("LeanCondensedMatter.Dependency",) * 2)
        self.assertEqual([line for line, _ in lines], [3, 4])
        self.assertEqual(diagnostics, [])

    def test_actual_bad_header_imports_stay_visible(self):
        _, _, diagnostics = self.check_source(
            'module\nimport LeanCondensedMatter.Missing\nimport LeanCondensedMatter.Example\n'
            'import LeanCondensedMatter.Dependency\nimport  LeanCondensedMatter.Dependency\n'
            'public import\n'
        )
        self.assertEqual([msg.split(":")[1] for msg in diagnostics], ["2", "3", "5", "6"])
        self.assertIn("has no source file", diagnostics[0])
        self.assertIn("imports itself", diagnostics[1])
        self.assertIn("duplicate import", diagnostics[2])
        self.assertIn("unsupported Lean import syntax", diagnostics[3])


class ImportContractTests(unittest.TestCase):
    def check_contracts(self, spec, imports=None):
        errors = []
        validate_spec(errors, spec)
        self.assertEqual(errors, [])
        with TemporaryDirectory() as tmp, patch("check_source_contracts.ROOT", Path(tmp)):
            if imports is not None:
                (Path(tmp) / "Example.lean").write_text(
                    "".join(f"import {name}\n" for name in imports), encoding="utf-8"
                )
            check_import_contracts(errors, spec)
        return errors

    def test_shared_owner_then_distinct_import_policies(self):
        path = "Example.lean"
        entries = [
            ("requiredImports", "required", "modules", ["L.A", "L.B"]),
            ("exactImports", "exact", "modules", ["L.A", "L.B"]),
            ("forbiddenImports", "forbidden", "modules", ["L.A"]),
            ("forbiddenImportPrefixes", "prefix", "prefixes", ["L.C"]),
        ]
        spec = {category: [{"id": name, "path": path, key: modules}]
                for category, name, key, modules in entries}
        self.assertEqual(self.check_contracts(spec), [
            f"source contract `{name}` missing import owner: {path}" for _, name, _, _ in entries
        ])
        self.assertEqual(self.check_contracts(spec, ["L.A", "L.A", "L.C.X"]), [
            "source contract `required`: Example.lean must import `L.B`",
            "source contract `exact`: Example.lean is missing `L.B`",
            "source contract `exact`: Example.lean imports unexpected `L.C.X`",
            "source contract `exact`: Example.lean imports `L.A` 2 times",
            "source contract `forbidden`: Example.lean must not import `L.A`",
            "source contract `prefix`: Example.lean must not import `L.C.X` from forbidden prefix `L.C`",
        ])

    def test_allowance_applies_only_inside_the_explicit_descendant(self):
        prefix = "LeanCondensedMatter.Models.MassiveDirac"
        contract = {"id": "modelOnly", "path": "Example.lean", "prefixes": [prefix],
                    "exceptPrefixes": [prefix + ".Model"]}
        spec = {"forbiddenImportPrefixes": [contract]}
        imports = [prefix + suffix for suffix in ["", ".Model", ".Model.Hamiltonian",
            ".Models", ".Vertex", "Extra.Model"]]
        errors = self.check_contracts(spec, imports)
        self.assertEqual(len(errors), 3)
        for name in [prefix, prefix + ".Models", prefix + ".Vertex"]:
            self.assertTrue(any(f"must not import `{name}`" in error for error in errors))

    def test_exception_cannot_allow_an_entire_forbidden_prefix(self):
        errors = []
        contract = {"id": "modelOnly", "path": "Example.lean", "prefixes": ["L.A"],
                    "exceptPrefixes": ["L.A", "L", "L.Aux"]}
        validate_spec(errors, {"forbiddenImportPrefixes": [contract]})
        self.assertEqual(len(errors), 3)
        self.assertTrue(all("strict descendant" in error for error in errors))


if __name__ == "__main__":
    unittest.main()
