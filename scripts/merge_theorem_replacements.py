#!/usr/bin/env python3
"""Merge proof-guided theorem replacement findings into the generated theorem catalog."""

from __future__ import annotations

import json
from pathlib import Path

CATALOG_PATH = Path("docs/generated/theorems.json")
REPLACEMENTS_PATH = Path("docs/generated/theorem-replacements.json")
MARKDOWN_PATH = Path("docs/generated/theorems.md")


def load_json(path: Path):
    with path.open(encoding="utf-8") as handle:
        return json.load(handle)


def main() -> None:
    catalog = load_json(CATALOG_PATH)
    findings = load_json(REPLACEMENTS_PATH)

    by_name = {entry["name"]: entry for entry in catalog}
    if len(by_name) != len(catalog):
        raise RuntimeError("theorem catalog contains duplicate declaration names")

    finding_targets = set()
    replacement_rows: list[tuple[str, list[str]]] = []
    defeq_rows: list[tuple[str, list[str]]] = []
    mathlib_replacement_rows: list[tuple[str, list[tuple[str, str]]]] = []
    mathlib_defeq_rows: list[tuple[str, list[str]]] = []
    resource_limited: list[tuple[str, list[str]]] = []
    project_shape_matches = 0
    project_discovery_probes = 0
    project_dependency_defeq_targets = 0
    project_discovery_defeq_targets = 0
    project_discovery_replacement_targets = 0
    mathlib_discovery_targets = 0
    mathlib_shape_matches = 0
    mathlib_discovery_probes = 0

    for finding in findings:
        target = finding["target"]
        if target in finding_targets:
            raise RuntimeError(f"duplicate replacement finding for {target}")
        finding_targets.add(target)
        if phases := finding.get("resourceLimitedPhases", []):
            resource_limited.append((target, phases))
        project_shape_matches += finding.get("projectDiscoveryShapeMatches", 0)
        project_discovery_probes += finding.get("projectDiscoveryProbedCandidateCount", 0)
        mathlib_shape_matches += finding.get("mathlibDiscoveryShapeMatches", 0)
        mathlib_discovery_probes += finding.get("mathlibDiscoveryProbedCandidateCount", 0)

        entry = by_name.get(target)
        if entry is None:
            raise RuntimeError(f"replacement finding target is absent from theorem catalog: {target}")

        defeq = sorted(set(finding.get("definitionallyEquivalentTo", [])))
        replacements = sorted(
            {
                candidate["name"]
                for candidate in finding.get("replacementCandidates", [])
                if candidate["name"] != entry.get("directWrapperOf")
            }
        )
        mathlib_defeq = sorted(set(finding.get("mathlibDefinitionallyEquivalentTo", [])))
        mathlib_replacements = sorted(
            {
                (candidate["name"], candidate["module"])
                for candidate in finding.get("mathlibReplacementCandidates", [])
            }
        )

        unknown = [name for name in defeq + replacements if name not in by_name]
        if unknown:
            raise RuntimeError(
                f"replacement finding for {target} references unknown declarations: {unknown}"
            )

        entry["definitionallyEquivalentTo"] = defeq
        entry["replacementCandidates"] = replacements
        entry["replacementCandidateCount"] = len(replacements)
        entry["mathlibDefinitionallyEquivalentTo"] = mathlib_defeq
        entry["mathlibReplacementCandidates"] = [name for name, _ in mathlib_replacements]
        entry["mathlibReplacementCandidateCount"] = len(mathlib_replacements)

        retained = bool(entry.get("retainedMention"))
        if defeq and not retained:
            defeq_rows.append((target, defeq))
            dependencies = set(finding.get("proofDependencies", []))
            project_dependency_defeq_targets += bool(dependencies.intersection(defeq))
            project_discovery_defeq_targets += bool(set(defeq) - dependencies)
        if replacements and not retained:
            replacement_rows.append((target, replacements))
            project_discovery_replacement_targets += bool(
                set(replacements) - set(finding.get("proofDependencies", []))
            )
        if mathlib_defeq and not retained:
            mathlib_defeq_rows.append((target, mathlib_defeq))
        if mathlib_replacements and not retained:
            mathlib_replacement_rows.append((target, mathlib_replacements))
        if not retained:
            mathlib_discovery_targets += bool(
                (set(mathlib_defeq) | {name for name, _ in mathlib_replacements})
                - set(finding.get("mathlibProofDependencies", []))
            )

    missing_findings = sorted(set(by_name) - finding_targets)
    if missing_findings:
        raise RuntimeError(
            "replacement audit is missing theorem catalog entries: " + ", ".join(missing_findings[:10])
        )

    with CATALOG_PATH.open("w", encoding="utf-8") as handle:
        json.dump(catalog, handle, ensure_ascii=False, indent=2)
        handle.write("\n")

    with MARKDOWN_PATH.open("a", encoding="utf-8") as handle:
        handle.write("\n## Proof-guided theorem replacement review queue\n\n")
        handle.write(
            "This advisory queue contains source-declared project theorems for which Lean can "
            "verify a specialization of another project or Mathlib theorem. Both searches "
            "include existing proof dependencies and a theorem-only imported discrimination tree, "
            "including Iff directions. New candidates are restricted to upstream imported modules; "
            "same-module and unrelated candidates are not searched. The search is bounded and "
            "incomplete; these are proof "
            "replacement candidates, not automatic API-deletion recommendations. Existing project "
            "direct-wrapper relations and semantically retained declarations are omitted here.\n\n"
        )
        handle.write(
            f"Definitionally equivalent proof-dependency targets: {project_dependency_defeq_targets}\n\n"
        )
        handle.write(
            f"Definitionally equivalent discovered project targets: {project_discovery_defeq_targets}\n\n"
        )
        handle.write(
            f"Project upstream theorem-tree search: {project_discovery_probes} candidate orientations probed "
            f"from {project_shape_matches} eligible matches (bounded per target); "
            f"{project_discovery_replacement_targets} unresolved discovered replacement targets.\n\n"
        )
        handle.write(f"Resource-limited targets: {len(resource_limited)} (partial audit).\n\n")
        for target, phases in resource_limited:
            handle.write(f"- `{target}`: {', '.join(phases)}\n")
        if resource_limited:
            handle.write("\n")
        handle.write(f"Replacement-candidate targets: {len(replacement_rows)}\n\n")
        for target, replacements in replacement_rows:
            rendered = ", ".join(f"`{name}`" for name in replacements)
            handle.write(f"- `{target}` → {rendered}\n")
        handle.write(
            f"Mathlib definitionally equivalent proof-dependency targets: "
            f"{len(mathlib_defeq_rows)}\n\n"
        )
        handle.write(f"Mathlib replacement-candidate targets: {len(mathlib_replacement_rows)}\n\n")
        handle.write(
            f"Mathlib upstream theorem-tree search: {mathlib_discovery_probes} candidate orientations probed "
            f"from {mathlib_shape_matches} eligible matches (bounded per target); "
            f"{mathlib_discovery_targets} unresolved discovered targets.\n\n"
        )
        for target, replacements in mathlib_replacement_rows:
            rendered = ", ".join(f"`{name}` ({module})" for name, module in replacements)
            handle.write(f"- `{target}` → {rendered}\n")

    print(
        "Merged theorem replacement audit: "
        f"{len(resource_limited)} resource-limited targets; "
        f"{len(defeq_rows)} project defeq targets; "
        f"{len(replacement_rows)} project replacement targets; "
        f"{len(mathlib_defeq_rows)} Mathlib defeq targets; "
        f"{len(mathlib_replacement_rows)} Mathlib replacement targets; "
        f"{project_discovery_probes}/{project_shape_matches} project discovery probes/eligible matches "
        f"({project_discovery_defeq_targets} unresolved defeq targets, "
        f"{project_discovery_replacement_targets} unresolved replacement targets); "
        f"{mathlib_discovery_probes}/{mathlib_shape_matches} Mathlib discovery probes/eligible matches "
        f"({mathlib_discovery_targets} unresolved targets)"
    )
    for target, replacements in replacement_rows:
        rendered = ", ".join(replacements)
        print(f"Project replacement: {target} -> {rendered}")
    for target, replacements in mathlib_replacement_rows:
        rendered = ", ".join(f"{name} ({module})" for name, module in replacements)
        print(f"Mathlib replacement: {target} -> {rendered}")


if __name__ == "__main__":
    main()
