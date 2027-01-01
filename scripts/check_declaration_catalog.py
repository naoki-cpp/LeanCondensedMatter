"""Validate compiled declaration graph and the unchanged theorem audit projection."""
import json
import re
from pathlib import Path
import sys


def validate(declarations, theorems):
    by_name = {row["name"]: row for row in declarations}
    assert declarations and len(by_name) == len(declarations), "empty catalog or duplicate names"
    assert list(by_name) == sorted(by_name), "catalog must be sorted"
    consumers = {name: [] for name in by_name}
    kinds = {"theorem", "def", "abbrev", "opaque", "axiom", "inductive",
             "constructor", "recursor", "quotient"}
    for row in declarations:
        assert row["kind"] in kinds
        assert isinstance(row["generated"], bool)
        assert isinstance(row["projection"], bool)
        assert row["module"] == "LeanCondensedMatter" or row["module"].startswith("LeanCondensedMatter.")
        assert row["sourceFile"] == row["module"].replace(".", "/") + ".lean"
        assert isinstance(row["statement"], str)
        if not row["generated"]:
            assert isinstance(row["sourceLine"], int) and row["sourceLine"] > 0
            assert isinstance(row["sourceColumn"], int) and row["sourceColumn"] >= 0
        for key in ("typeDependencies", "valueDependencies"):
            assert row[key] == sorted(set(row[key])), (row["name"], key)
            assert all(name in by_name for name in row[key]), (row["name"], key, "dangling edge")
        assert row["dependencies"] == sorted(set(row["typeDependencies"]) | set(row["valueDependencies"])), row["name"]
        assert row["name"] not in row["dependencies"]
        for dependency in row["dependencies"]:
            consumers[dependency].append(row["name"])
    # Catalog source names are sorted and unique, so the transpose is too.
    for row in declarations:
        assert row["dependents"] == consumers[row["name"]], (row["name"], "disagrees with compiled consumers")
    for theorem in theorems:
        row = by_name[theorem["name"]]
        assert row["kind"] == "theorem" and not row["generated"]
        for key, value in theorem.items():
            if key not in {"dependencies", "dependents"}:
                assert row[key] == value, (row["name"], key, "audit changed")
        # Independently reconstruct the source-level edges from the raw graph.
        pending = list(row["valueDependencies"])
        seen = {row["name"]}
        expected = set()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            dep = by_name[name]
            if dep["generated"]:
                pending.extend(dep["valueDependencies"])
            elif dep["kind"] == "theorem" and not dep["projection"]:
                expected.add(name)
        assert set(theorem["dependencies"]) == expected, (row["name"], "source dependencies")



AXIOM_FIELDS = ("standardAxioms", "projectAxioms", "externalAxioms", "sorryAxioms")


def validate_provenance(declarations, theorems):
    project_axioms = {row["name"] for row in declarations if row["kind"] == "axiom"}
    standard_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for row in declarations:
        axioms = row["axioms"]
        name = row["name"]
        assert axioms == sorted(set(axioms)), (name, "unsorted kernel dependencies")
        split = [name for key in AXIOM_FIELDS for name in row[key]]
        assert sorted(split) == axioms, (name, "axiom categories are not a partition")
        assert set(row["standardAxioms"]) == set(axioms) & standard_axioms, name
        assert set(row["projectAxioms"]) == set(axioms) & project_axioms, name
        assert row["sorryAxioms"] == (["sorryAx"] if "sorryAx" in axioms else []), name
    for theorem in theorems:
        hypotheses = theorem["hypotheses"]
        indices = [item["index"] for item in hypotheses]
        assert indices == sorted(set(indices)), theorem["name"]
        for item in hypotheses:
            assert type(item["index"]) is int and item["index"] >= 0, item
            assert isinstance(item["name"], str), item
            assert type(item["implicit"]) is bool and type(item["usedByType"]) is bool, item
            assert item["usedByProof"] is None or type(item["usedByProof"]) is bool, item
            annotation = item["physicalAnnotation"]
            assert annotation is None or (isinstance(annotation, str) and annotation.strip()), item


def validate_physical_provenance(theorems):
    by_name = {row["name"]: row for row in theorems}
    name = "QuantumTheory.gibbsState_minimizes_helmholtzFreeEnergy"
    row = by_name[name]
    labeled = [item["name"] for item in row["hypotheses"]
               if item["physicalAnnotation"] is not None]
    assert labeled == ["hβ"], (name, labeled)
    assert "hβ" not in row["axioms"], name
    identity = by_name["QuantumTheory.gibbsState_helmholtzFreeEnergy_eq"]
    assert not any(item["physicalAnnotation"] for item in identity["hypotheses"]), identity["name"]


def disposition_resolver(declarations):
    """Independent integrity check of the Lean audit's source-backed identity rule."""
    exact = {row["name"] for row in declarations if not row["generated"]}
    by_base = {}
    for name in sorted(exact):
        by_base.setdefault(name.rsplit(".", 1)[-1], []).append(name)

    def resolve(token):
        if token in exact:
            return token
        candidates = by_base.get(token.rsplit(".", 1)[-1], [])
        if "." not in token and len(candidates) == 1:
            return candidates[0]
        status = "ambiguous" if "." not in token and candidates else "missing"
        raise AssertionError((status, token, candidates))

    return resolve


def validate_completed_catalog(document, declarations, theorems=None):
    """Check completed table declaration names and their owning source files."""
    declared = {row["name"]: row for row in declarations if not row["generated"]}
    resolve = disposition_resolver(declarations)
    completed = set()
    header = "| Target | Track | Lean declaration(s) | Source |"
    assert document.count(header) == 1, "missing or duplicate completed table"
    rows = document.split(header, 1)[1].splitlines()[2:]
    count = 0
    for line in rows:
        if not line.startswith("|"):
            break
        columns = line.strip("|").split("|")
        assert len(columns) == 4, ("invalid completed row", line)
        names, sources = (re.findall(r"`([^`]+)`", column) for column in columns[2:])
        names = [resolve(name) for name in names]
        completed.update(names)
        assert names and sources, ("missing completed declarations or sources", line)
        assert len(names) == len(set(names)) and len(sources) == len(set(sources)), (
            "duplicate completed declaration or source", line)
        actual_sources = {declared[name]["sourceFile"] for name in names}
        assert actual_sources == set(sources), (
            "completed declaration source mismatch", names,
            sorted(actual_sources), sorted(sources))
        count += 1
    assert count, "empty completed table"
    if theorems is not None:
        for row in theorems:
            assert row["completedMention"] == (row["terminal"] and row["name"] in completed), (
                "completedMention disagrees with the completed table", row["name"])


def validate_retained_catalog(document, declarations, theorems):
    """Check all retained names against compiled declarations, not source-text matches."""
    theorem_header = "## Retained declarations\n"
    other_header = "## Other retained API contracts (outside theorem audit)\n"
    assert document.count(theorem_header) == 1
    assert document.count(other_header) == 1
    theorem_section, other_section = document.split(theorem_header, 1)[1].split(
        other_header, 1
    )

    theorem_lines = [line for line in theorem_section.splitlines()
                     if line.startswith("- ")]
    api_lines = [line for line in other_section.splitlines()
                 if line.startswith("- ")]
    theorem_names = []
    for line in theorem_lines:
        match = re.fullmatch(r"- `([^`]+)`(?: —.*)?", line)
        assert match is not None, ("invalid retained theorem entry", line)
        theorem_names.append(match.group(1))
    api_names = []
    for line in api_lines:
        match = re.fullmatch(r"- \*\*`([^`]+)`\*\* — .+", line)
        assert match is not None, ("invalid non-theorem API entry", line)
        api_names.append(match.group(1))

    resolve = disposition_resolver(declarations)
    theorem_names = [resolve(token) for token in theorem_names]
    names = theorem_names + api_names
    assert len(names) == len(set(names)), "duplicate retained declaration names"
    declared = {row["name"]: row for row in declarations}
    unknown = sorted(set(names) - set(declared))
    assert not unknown, ("stale retained declarations", unknown)

    invalid_theorems = sorted(name for name in theorem_names
                              if declared[name]["kind"] != "theorem" or
                              declared[name]["projection"])
    assert not invalid_theorems, ("non-auditable retained theorem entries", invalid_theorems)
    # Lean stores proof-valued structure fields as theorem-kind projections. They are
    # structural APIs, not independently audited theorem declarations.
    wrong_other = sorted(name for name in api_names
                         if declared[name]["kind"] == "theorem" and
                         not declared[name]["projection"])
    assert not wrong_other, ("non-projection theorems listed as other APIs", wrong_other)

    audit_names = {row["name"] for row in theorems if row["retainedMention"]}
    assert audit_names == set(theorem_names), (
        "retainedMention disagrees with the retained theorem list",
        sorted(audit_names - set(theorem_names)),
        sorted(set(theorem_names) - audit_names),
    )



def validate_reviewed_definition_bodies(declarations):
    """Check the compiled pilot selection and lexical scope of structured body nodes."""
    expected = {
        "QuantumTheory.IsSelfEnergy",
        "QuantumTheory.spectralParameterOfRegulator",
        "QuantumTheory.ConservationLaw.heisenbergScale",
        "Finpartition.partitionProduct",
        "Finpartition.weightedPartitionSum",
    }
    bodies = {
        row["name"]: row for row in declarations
        if (row.get("structuredStatement") or {}).get("definitionBody") is not None
    }
    assert set(bodies) == expected, ("reviewed body selection mismatch",
                                     sorted(expected - set(bodies)),
                                     sorted(set(bodies) - expected))

    def visit(node, scope):
        assert isinstance(node, dict), ("invalid presentation node", node)
        kind = node["kind"]
        if "traceTarget" in node:
            visit(node["traceTarget"], scope)
        if "valueType" in node:
            visit(node["valueType"], scope)
        if kind == "arrow":
            visit(node["domain"], scope)
            visit(node["codomain"], scope)
        elif kind == "var":
            assert node["id"] in scope, ("unbound variable in definition body", node)
        elif kind == "lambda":
            binder = node["binder"]
            assert binder["id"] not in scope, ("duplicate lambda ID", binder)
            visit(binder["type"], scope)
            visit(node["body"], scope | {binder["id"]})
        elif kind == "app":
            visit(node["fn"], scope)
            for argument in node["args"]:
                visit(argument, scope)
        else:
            assert kind in {"const", "sort", "text"}, ("unknown presentation node", kind)

    for name, row in bodies.items():
        assert row["kind"] in {"def", "abbrev"} and not row["generated"], name
        presentation = row["structuredStatement"]
        body = presentation["definitionBody"]
        assert isinstance(body.get("text"), str) and body["text"].strip(), name
        visit(body, {binder["id"] for binder in presentation["binders"]})
    print(f"Validated {len(bodies)} reviewed definition bodies")


def validate_numeral_presentation(declarations):
    """A compiled statement must distinguish its numeral from a bare OfNat application."""
    name = "QuantumTheory.SpectralSide.sign_retarded"
    row = next(row for row in declarations if row["name"] == name)
    conclusion = row["structuredStatement"]["conclusion"]
    assert conclusion["kind"] == "app" and conclusion["fn"]["name"] == "Eq", name
    rhs = conclusion["args"][1]
    assert rhs["kind"] == "text" and rhs["text"] == "1", (name, rhs)


def validate_trace_presentation(declarations):
    """Verify the actual compiled expectation trace retains its operator index."""
    name = "QuantumTheory.DensityOperator.expectation_apply"
    row = next(row for row in declarations if row["name"] == name)
    rhs = row["structuredStatement"]["conclusion"]["args"][1]
    assert rhs["fn"]["name"] == "ContinuousLinearMap.IsTraceClass.trace", (name, rhs)
    target = rhs["traceTarget"]
    assert target["kind"] == "app" and target["fn"]["name"] == "HMul.hMul", (name, target)


def main():
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("docs/generated")
    declarations = json.loads((directory / "declarations.json").read_text(encoding="utf-8"))
    theorems = json.loads((directory / "theorems.json").read_text(encoding="utf-8"))
    validate(declarations, theorems)
    validate_provenance(declarations, theorems)
    validate_physical_provenance(theorems)
    validate_reviewed_definition_bodies(declarations)
    validate_numeral_presentation(declarations)
    validate_trace_presentation(declarations)
    completed = Path("docs/completed.md").read_text(encoding="utf-8")
    validate_completed_catalog(completed, declarations, theorems)
    retained = Path("docs/theorem-catalog-retained.md").read_text(encoding="utf-8")
    validate_retained_catalog(retained, declarations, theorems)
    # Check the canonical mixed-time shuffle and normalized-pair equivalence.
    owner = "Combinatorics.VertexDiagram.EvenBlocks"
    expected = {f"{owner}.componentMixedPairEquiv", f"{owner}.componentMixedPositionShuffle"}
    rows = [row for row in declarations if not row["generated"] and row["name"] in expected]
    assert len(rows) == len(expected), "missing general mixed-component definitions"
    assert {row["name"] for row in rows} == expected
    assert all(row["kind"] == "def" for row in rows)
    assert all(row["dependencies"] for row in rows), "definitions must retain dependency edges"
    # Componentwise multiplication uses the generic FiniteComponents API; the
    # scalar Schwartz product rules remain in SchwartzKinetic1D.
    rows = {row["name"]: row for row in declarations
            if row["sourceFile"].endswith("/Schwartz1D.lean") and not row["generated"]}
    name = "SchwartzComponents1D.multiplicationLinear"
    assert name in rows and rows[name]["kind"] == "def", name
    assert rows[name]["dependencies"], name
    name = "SchwartzKinetic1D.derivative_multiplication_apply"
    assert name in rows and rows[name]["kind"] == "theorem", name
    print(f"Validated {len(declarations)} declarations and {len(theorems)} theorem audit entries")


if __name__ == "__main__":
    main()
