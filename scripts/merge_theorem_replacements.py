#!/usr/bin/env python3
"""Merge proof-guided theorem replacement findings into the generated theorem catalog."""

from __future__ import annotations

import json
from pathlib import Path

CATALOG_PATH = Path("docs/generated/theorems.json")
REPLACEMENTS_PATH = Path("docs/generated/theorem-replacements.json")
DECLARATIONS_PATH = Path("docs/generated/declarations.json")
MARKDOWN_PATH = Path("docs/generated/theorems.md")
REVIEW_QUEUE = "\n## Proof-guided theorem replacement review queue\n\n"


def load_json(path: Path):
    with path.open(encoding="utf-8") as handle:
        return json.load(handle)


def write_json(path, rows):
    with path.open("w", encoding="utf-8") as handle:
        json.dump(rows, handle, ensure_ascii=False, indent=2)
        handle.write("\n")


def review_findings(finding, defeq, replacements, mathlib_defeq, mathlib_replacements, by_name):
    project_deps = set(finding.get("proofDependencies", []))
    mathlib_deps = set(finding.get("mathlibProofDependencies", []))
    return [
        {
            "name": name, "relation": relation, "scope": scope,
            "evidence": "proofDependency" if name in deps else "boundedSearch",
            **({"module": module} if module else {}),
        }
        for relation, scope, candidates, deps in (
            ("definitional", "project", [(n, by_name[n].get("module")) for n in defeq], project_deps),
            ("specialization", "project", [(n, by_name[n].get("module")) for n in replacements], project_deps),
            ("definitional", "mathlib", [(n, None) for n in mathlib_defeq], mathlib_deps),
            ("specialization", "mathlib", mathlib_replacements, mathlib_deps),
        )
        for name, module in candidates
    ]


def main() -> None:
    catalog = load_json(CATALOG_PATH)
    findings = load_json(REPLACEMENTS_PATH)

    by_name = {entry["name"]: entry for entry in catalog}
    if len(by_name) != len(catalog):
        raise RuntimeError("theorem catalog contains duplicate declaration names")

    finding_targets = set()
    replacement_rows: list[tuple[str, list[str]]] = []
    defeq_count = 0
    mathlib_replacement_rows: list[tuple[str, list[tuple[str, str]]]] = []
    mathlib_defeq_count = 0
    mathlib_shape_matches = 0
    mathlib_discovery_probes = 0

    for finding in findings:
        target = finding["target"]
        if target in finding_targets:
            raise RuntimeError(f"duplicate replacement finding for {target}")
        finding_targets.add(target)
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

        entry["reviewFindings"] = review_findings(
            finding, defeq, replacements, mathlib_defeq, mathlib_replacements, by_name)
        retained = bool(entry.get("retainedMention"))
        # Rerunning after changed findings must not leave a stale queue marker.
        entry["reviewQueues"] = [tag for tag in entry.get("reviewQueues", []) if tag != "replacement"]
        if entry["reviewFindings"] and not retained:
            entry["reviewQueues"].append("replacement")
        if defeq and not retained:
            defeq_count += 1
        if replacements and not retained:
            replacement_rows.append((target, replacements))
        if mathlib_defeq and not retained:
            mathlib_defeq_count += 1
        if mathlib_replacements and not retained:
            mathlib_replacement_rows.append((target, mathlib_replacements))

    missing_findings = sorted(set(by_name) - finding_targets)
    if missing_findings:
        raise RuntimeError(
            "replacement audit is missing theorem catalog entries: " + ", ".join(missing_findings[:10])
        )

    write_json(CATALOG_PATH, catalog)
    # The declaration graph was generated before proof-replacement verification.
    # Join by the same fully-qualified canonical identity, keeping graph edges intact.
    if DECLARATIONS_PATH.exists():
        declarations = load_json(DECLARATIONS_PATH)
        for row in declarations:
            if entry := by_name.get(row["name"]):
                row.update((key, value) for key, value in entry.items()
                           if key not in {"dependencies", "dependents"})
        write_json(DECLARATIONS_PATH, declarations)

    # The generated review queue is the final section. Preserve the catalog
    # portion and replace any previous queue on a rerun.
    report = MARKDOWN_PATH.read_text(encoding="utf-8") if MARKDOWN_PATH.exists() else ""
    with MARKDOWN_PATH.open("w", encoding="utf-8") as handle:
        handle.write(report.partition(REVIEW_QUEUE)[0] + REVIEW_QUEUE)
        handle.write(
            "This advisory queue contains source-declared project theorems for which Lean can "
            "verify a direct specialization of another project or Mathlib theorem. Mathlib candidates "
            "include both existing proof dependencies and structurally indexed theorems not used in "
            "the original proof. The discovery search is bounded and incomplete; these are proof "
            "replacement candidates, not automatic API-deletion recommendations. Existing project "
            "direct-wrapper relations and semantically retained declarations are omitted here.\n\n"
        )
        handle.write(f"Definitionally equivalent proof-dependency targets: {defeq_count}\n\n")
        handle.write(f"Replacement-candidate targets: {len(replacement_rows)}\n\n")
        for target, replacements in replacement_rows:
            rendered = ", ".join(f"`{name}`" for name in replacements)
            handle.write(f"- `{target}` → {rendered}\n")
        handle.write(
            f"Mathlib definitionally equivalent proof-dependency targets: "
            f"{mathlib_defeq_count}\n\n"
        )
        handle.write(f"Mathlib replacement-candidate targets: {len(mathlib_replacement_rows)}\n\n")
        handle.write(
            f"Mathlib structural discovery: {mathlib_discovery_probes} candidates probed "
            f"from {mathlib_shape_matches} shape matches (bounded per target).\n\n"
        )
        for target, replacements in mathlib_replacement_rows:
            rendered = ", ".join(f"`{name}` ({module})" for name, module in replacements)
            handle.write(f"- `{target}` → {rendered}\n")

    print(
        "Merged theorem replacement audit: "
        f"{defeq_count} project defeq targets; "
        f"{len(replacement_rows)} project replacement targets; "
        f"{mathlib_defeq_count} Mathlib defeq targets; "
        f"{len(mathlib_replacement_rows)} Mathlib replacement targets; "
        f"{mathlib_discovery_probes}/{mathlib_shape_matches} Mathlib discovery probes/shape matches"
    )
    for target, replacements in replacement_rows:
        rendered = ", ".join(replacements)
        print(f"Project replacement: {target} -> {rendered}")
    for target, replacements in mathlib_replacement_rows:
        rendered = ", ".join(f"{name} ({module})" for name, module in replacements)
        print(f"Mathlib replacement: {target} -> {rendered}")


if __name__ == "__main__":
    main()
