"""Generate the legacy audit and a declaration graph over every project source module.

Run in CI with Lean/Lake installed. The public umbrella remains the audit boundary;
the Explorer imports all source modules in a temporary copy of the collector.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from export_module_import_graph import export_modules


ROOT = Path(__file__).resolve().parents[1]


def collector_source(source, modules):
    imports = "\n".join(f"import {name}" for name in sorted(set(modules)))
    anchor = "import LeanCondensedMatter\n"
    assert source.count(anchor) == 1, "collector import boundary changed"
    return source.replace(anchor, imports + "\n", 1)


def module_fingerprints(inventory, root):
    """Fingerprint project source and transitive imports for the experimental presentation cache."""
    graph = {row["name"]: row for row in inventory}
    inputs = ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
              "scripts/TheoremCatalog.lean", "scripts/generate_declaration_catalog.py",
              "scripts/export_module_import_graph.py", "scripts/architecture_audit_common.py")
    context = sha256(compact_json([
        sorted(graph),
        [(path, sha256((root / path).read_bytes()).hexdigest()) for path in inputs],
    ])).hexdigest()
    fingerprints = {}
    visiting = set()

    def fingerprint(name):
        if name in fingerprints:
            return fingerprints[name]
        if name in visiting or name not in graph:
            raise ValueError(f"invalid project import closure: {name}")
        visiting.add(name)
        row = graph[name]
        source = sha256((root / row["sourceFile"]).read_bytes()).hexdigest()
        dependencies = [(dep, fingerprint(dep)) for dep in sorted(row["imports"])]
        digest = sha256(compact_json([context, name, source, dependencies])).hexdigest()
        visiting.remove(name)
        fingerprints[name] = digest
        return digest

    for name in graph:
        fingerprint(name)
    return fingerprints


def cached_presentations(path, fingerprints):
    try:
        previous = json.loads(path.read_text(encoding="utf-8"))
        if previous["version"] != 1:
            return {}
        modules = previous["modules"]
        if not isinstance(modules, dict):
            return {}
    except (OSError, ValueError, KeyError, TypeError):
        return {}

    presentations = {}
    for name, fingerprint in fingerprints.items():
        entry = modules.get(name)
        if not isinstance(entry, dict) or entry.get("fingerprint") != fingerprint:
            continue
        statements = entry.get("statements")
        if isinstance(statements, dict):
            presentations.update((decl, value) for decl, value in statements.items()
                                 if isinstance(value, dict) and value.get("version") == 1)
    return presentations


def save_presentations(path, fingerprints, declarations):
    modules = {}
    for row in declarations:
        value = row.get("structuredStatement")
        module = row["module"]
        if not isinstance(value, dict) or module not in fingerprints:
            continue
        entry = modules.setdefault(module, {
            "fingerprint": fingerprints[module], "statements": {},
        })
        entry["statements"][row["name"]] = value
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        temporary = Path(handle.name)
        try:
            handle.write(compact_json({"version": 1, "modules": modules}))
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    temporary.replace(path)


def generate(presentation_cache=None):
    inventory = export_modules()["modules"]
    modules = [row["name"] for row in inventory]
    source = collector_source((ROOT / "scripts/TheoremCatalog.lean").read_text(encoding="utf-8"), modules)
    environment = os.environ.copy()
    environment["LCM_CATALOG_MODE"] = "audit"
    subprocess.run(["lake", "env", "lean", "scripts/TheoremCatalog.lean"],
                   cwd=ROOT, env=environment, check=True)
    # Source modules outside the public umbrella may not yet have compiled artifacts.
    subprocess.run(["lake", "build", *["+" + name for name in modules]], cwd=ROOT, check=True)
    environment["LCM_CATALOG_MODE"] = "declarations"
    with tempfile.TemporaryDirectory(prefix="declaration-catalog-", dir=ROOT / "scripts") as directory:
        collector = Path(directory) / "AllDeclarations.lean"
        collector.write_text(source, encoding="utf-8")
        environment.pop("LCM_PRESENTATION_CACHE", None)
        if presentation_cache is not None:
            fingerprints = module_fingerprints(inventory, ROOT)
            cached = cached_presentations(presentation_cache, fingerprints)
            cache_input = Path(directory) / "presentations.json"
            cache_input.write_bytes(compact_json(cached))
            environment["LCM_PRESENTATION_CACHE"] = str(cache_input.resolve())
            print(f"Experimental presentation cache: {len(cached)} candidate hits", flush=True)
        subprocess.run(["lake", "env", "lean", str(collector.relative_to(ROOT))],
                       cwd=ROOT, env=environment, check=True)
        if presentation_cache is not None:
            declarations = json.loads((ROOT / "docs/generated/declarations.json").read_text(
                encoding="utf-8"))
            save_presentations(presentation_cache, fingerprints, declarations)


def compact_json(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


# The Explorer is a projection of the full audit, not another audit artifact.
EXPLORER_FIELDS = (
    "kind", "generated", "docString",
    "declarationStartLine", "sourceLine", "sourceEndLine", "axioms",
    "terminal", "compiledConsumerCount", "singleCompiledConsumer",
    "retainedMention", "completedMention",
)


def explorer_detail(declaration):
    """Add provenance to lazy module details, keeping the structured statement schema."""
    structure = declaration.get("structuredStatement")
    evidence = {}
    classes = ("standardAxioms", "projectAxioms", "externalAxioms", "sorryAxioms")
    if all(isinstance(declaration.get(key), list) for key in classes):
        evidence["kernelAxioms"] = {key: declaration[key] for key in classes if declaration[key]}
    if "hypotheses" in declaration:
        evidence["hypotheses"] = declaration["hypotheses"]
    extras = {}
    if evidence:
        extras["provenance"] = evidence
    for field in ("reviewFindings", "retainedRationale", "singleConsumerChain"):
        if declaration.get(field):
            extras[field] = declaration[field]
    return {**(structure or {}), **extras} if extras else structure


def shard_writer(destination, folder):
    """Store a deterministic JSON payload and return its path relative to the export root."""
    directory = destination / folder
    directory.mkdir(parents=True, exist_ok=True)

    def write(value):
        payload = compact_json(value)
        filename = sha256(payload).hexdigest() + ".json"
        (directory / filename).write_bytes(payload)
        return folder + "/" + filename

    return write


def write_module_shards(declarations, destination, folder, project, *, optional=False):
    groups = {}
    for row in declarations:
        value = project(row)
        if not optional or value is not None:
            groups.setdefault(row["module"], {})[row["name"]] = value
    write = shard_writer(destination, folder)
    return {module: write(dict(sorted(rows.items()))) for module, rows in sorted(groups.items())}


def module_region(module):
    return ".".join(module.split(".")[:2])


def explorer_module_summary(declarations):
    """Aggregate root module regions without exporting declaration identifiers."""
    groups = {}
    for row in declarations:
        group = module_region(row["module"])
        bucket = (row["kind"], bool(row.get("generated")))
        counts = groups.setdefault(group, {})
        value = counts.setdefault(bucket, {"kind": bucket[0], "generated": bucket[1],
                                          "total": 0, "proved": 0, "missingAxiomData": 0})
        value["total"] += 1
        if row["kind"] == "theorem":
            axioms = row.get("axioms")
            if not isinstance(axioms, list):
                value["missingAxiomData"] += 1
            elif "sorryAx" not in axioms:
                value["proved"] += 1
    return {"version": 1, "groups": [
        {"module": module, "counts": [counts[key] for key in sorted(counts)]}
        for module, counts in sorted(groups.items())
    ]}


def explorer_search_index(declarations, *, include_docs=True):
    """Project only the fields used for search, with interned module names."""
    modules = sorted({row["module"] for row in declarations})
    module_ids = {name: i for i, name in enumerate(modules)}
    entries = []
    for row in sorted(declarations, key=lambda row: row["name"]):
        entry = [row["name"], module_ids[row["module"]], row["kind"],
                 bool(row.get("generated"))]
        if include_docs and row.get("docString"):
            entry.append(row["docString"])
        entries.append(entry)
    return {"version": 1, "moduleNames": modules, "entries": entries}


def write_region_indexes(declarations, destination, structured_modules, statement_modules):
    """Partition declarations by top-level region; intern all local and cross-region names."""
    regions = {}
    for row in declarations:
        region = module_region(row["module"])
        regions.setdefault(region, []).append(row)
    write = shard_writer(destination, "declaration-regions")
    paths = {}
    for region, entries in sorted(regions.items()):
        entries = sorted(entries, key=lambda row: row["name"])
        owners = sorted({row["module"] for row in entries})
        module_ids = {name: i for i, name in enumerate(owners)}
        names = sorted({row["name"] for row in entries} | {
            name for row in entries
            for key in ("typeDependencies", "valueDependencies", "dependents", "compiledConsumers")
            for name in row.get(key, [])
        } | {row["directWrapperOf"] for row in entries if row.get("directWrapperOf") is not None})
        ids = {name: i for i, name in enumerate(names)}
        rows = []
        for declaration in entries:
            row = {key: declaration[key] for key in EXPLORER_FIELDS if key in declaration}
            if declaration.get("reviewQueues"):
                row["reviewQueues"] = declaration["reviewQueues"]
            module = declaration["module"]
            row["name"] = ids[declaration["name"]]
            row["module"] = module_ids[module]
            for key in ("typeDependencies", "valueDependencies", "dependents", "compiledConsumers"):
                if declaration.get(key):
                    row[key] = [ids[name] for name in declaration[key]]
            if declaration.get("directWrapperOf") is not None:
                row["directWrapperOf"] = ids[declaration["directWrapperOf"]]
            rows.append(row)
        paths[region] = write({
            "version": 1, "region": region, "names": names, "moduleNames": owners,
            "modules": {name: structured_modules[name] for name in owners if name in structured_modules},
            "statementModules": {name: statement_modules[name] for name in owners},
            "declarations": rows,
        })
    return paths


def export_explorer_data(declarations, destination, *, source_commit=None):
    """Keep searchable metadata in the index and structured statements in module shards."""
    if source_commit is not None and not re.fullmatch("[0-9a-f]{40}", source_commit):
        raise ValueError("invalid catalog source commit")
    modules = write_module_shards(
        declarations, destination, "declaration-details", explorer_detail, optional=True,
    )

    # Content-addressed shard names let clients detect a publication change
    # instead of accidentally combining incompatible declaration snapshots.
    statement_modules = write_module_shards(
        declarations, destination, "declaration-statements", lambda row: row["statement"],
    )
    summary = explorer_module_summary(declarations)
    # Bind Lean source ranges to the published checkout without re-keying unchanged shards.
    if source_commit is not None:
        summary["sourceCommit"] = source_commit
    paths = write_region_indexes(declarations, destination, modules, statement_modules)
    for group in summary["groups"]:
        group["path"] = paths[group["module"]]
    write_directory = shard_writer(destination, "declaration-directories")
    summary["directoryPath"] = write_directory(explorer_search_index(declarations, include_docs=False))
    (destination / "module-summary.json").write_bytes(compact_json(summary))
    (destination / "declaration-search.json").write_bytes(
        compact_json(explorer_search_index(declarations)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--export-explorer", type=Path, metavar="DESTINATION")
    parser.add_argument("--presentation-cache", type=Path, metavar="FILE",
                        help="experimental module-local cache; off by default")
    args = parser.parse_args()
    if args.export_explorer is not None and args.presentation_cache is not None:
        parser.error("choose generation with a presentation cache or Explorer export")
    try:
        if args.export_explorer is None:
            generate(args.presentation_cache)
        else:
            declarations = json.loads((ROOT / "docs/generated/declarations.json").read_text(
                encoding="utf-8"))
            export_explorer_data(declarations, args.export_explorer,
                                 source_commit=os.environ.get("TARGET_SHA"))
    except subprocess.CalledProcessError as error:
        # The child already prints its diagnostics; avoid repeating every module argument.
        raise SystemExit(error.returncode) from None
