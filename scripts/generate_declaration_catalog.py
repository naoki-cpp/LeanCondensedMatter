"""Generate the legacy audit and a declaration graph over every project source module.

Run in CI with Lean/Lake installed. The public umbrella remains the audit boundary;
the Explorer imports all source modules in a temporary copy of the collector.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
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
    "kind", "generated", "statement", "docString", "sourceUrl",
    "declarationStartLine", "sourceLine", "sourceEndLine", "axioms",
    "terminal", "compiledConsumerCount", "singleCompiledConsumer",
    "retainedMention", "completedMention",
)


def compact_explorer_index(declarations, shards):
    """Encode each project declaration name once and derive reverse/union edges in the reader."""
    declarations = sorted(declarations, key=lambda row: row["name"])
    names = {row["name"]: i for i, row in enumerate(declarations)}
    module_names = sorted({row["module"] for row in declarations})
    module_ids = {name: i for i, name in enumerate(module_names)}
    rows = []
    for declaration in declarations:
        module = declaration["module"]
        row = {key: declaration[key] for key in EXPLORER_FIELDS if key in declaration}
        row["name"] = declaration["name"]
        row["module"] = module_ids[module]
        source_file = module.replace(".", "/") + ".lean"
        if declaration.get("sourceFile") != source_file:
            row["sourceFile"] = declaration.get("sourceFile")
        for key in ("typeDependencies", "valueDependencies"):
            refs = declaration.get(key, [])
            if refs:
                row[key] = [names[name] for name in refs]
        # Audit consumers and wrapper targets can refer to names outside the graph.
        if declaration.get("compiledConsumers"):
            row["compiledConsumers"] = [names.get(name, name)
                                        for name in declaration["compiledConsumers"]]
        if declaration.get("directWrapperOf") is not None:
            name = declaration["directWrapperOf"]
            row["directWrapperOf"] = names.get(name, name)
        rows.append(row)
    return {"version": 2, "moduleNames": module_names,
            "modules": shards, "declarations": rows}


def write_statement_shards(declarations, destination):
    """Store the original Lean types separately from structured presentations."""
    directory = destination / "declaration-statements"
    directory.mkdir(parents=True, exist_ok=True)
    statements = {}
    for row in declarations:
        statements.setdefault(row["module"], {})[row["name"]] = row["statement"]
    modules = {}
    for module, rows in sorted(statements.items()):
        payload = compact_json(dict(sorted(rows.items())))
        filename = sha256(payload).hexdigest() + ".json"
        (directory / filename).write_bytes(payload)
        modules[module] = "declaration-statements/" + filename
    return modules


def explorer_module_summary(declarations):
    """Aggregate root module regions without exporting declaration identifiers."""
    groups = {}
    for row in declarations:
        module = row["module"]
        parts = module.split(".")
        group = ".".join(parts[:2])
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
        region = ".".join(row["module"].split(".")[:2])
        regions.setdefault(region, []).append(row)
    directory = destination / "declaration-regions"
    directory.mkdir(parents=True, exist_ok=True)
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
            row = {key: declaration[key] for key in EXPLORER_FIELDS
                   if key != "statement" and key in declaration}
            module = declaration["module"]
            row["name"] = ids[declaration["name"]]
            row["module"] = module_ids[module]
            if declaration.get("sourceFile") != module.replace(".", "/") + ".lean":
                row["sourceFile"] = declaration.get("sourceFile")
            for key in ("typeDependencies", "valueDependencies", "dependents", "compiledConsumers"):
                if declaration.get(key):
                    row[key] = [ids[name] for name in declaration[key]]
            if declaration.get("directWrapperOf") is not None:
                row["directWrapperOf"] = ids[declaration["directWrapperOf"]]
            rows.append(row)
        payload = compact_json({
            "version": 1, "region": region, "names": names, "moduleNames": owners,
            "modules": {name: structured_modules[name] for name in owners if name in structured_modules},
            "statementModules": {name: statement_modules[name] for name in owners},
            "declarations": rows,
        })
        filename = sha256(payload).hexdigest() + ".json"
        (directory / filename).write_bytes(payload)
        paths[region] = "declaration-regions/" + filename
    return paths


def export_explorer_data(declarations, destination):
    """Keep searchable metadata in the index and structured statements in module shards."""
    details = {}
    index = []
    for declaration in declarations:
        row = dict(declaration)
        statement = row.pop("structuredStatement", None)
        if statement is not None:
            details.setdefault(row["module"], {})[row["name"]] = statement
        index.append(row)

    directory = destination / "declaration-details"
    directory.mkdir(parents=True, exist_ok=True)
    modules = {}
    for module, statements in sorted(details.items()):
        payload = compact_json(dict(sorted(statements.items())))
        filename = sha256(payload).hexdigest() + ".json"
        (directory / filename).write_bytes(payload)
        modules[module] = "declaration-details/" + filename

    # Content-addressed shard names let clients detect a publication change
    # instead of accidentally combining incompatible declaration snapshots.
    (destination / "declaration-index.json").write_bytes(compact_json({
        "version": 1, "modules": modules, "declarations": index,
    }))
    compact = compact_explorer_index(index, modules)
    (destination / "declaration-index-v2.json").write_bytes(compact_json(compact))
    compact["version"] = 3
    compact["statementModules"] = write_statement_shards(declarations, destination)
    for row in compact["declarations"]:
        row.pop("statement", None)
    (destination / "declaration-index-v3.json").write_bytes(compact_json(compact))
    summary = explorer_module_summary(declarations)
    paths = write_region_indexes(declarations, destination, modules, compact["statementModules"])
    for group in summary["groups"]:
        group["path"] = paths[group["module"]]
    directory = destination / "declaration-directories"
    directory.mkdir(parents=True, exist_ok=True)
    payload = compact_json(explorer_search_index(declarations, include_docs=False))
    filename = sha256(payload).hexdigest() + ".json"
    (directory / filename).write_bytes(payload)
    summary["directoryPath"] = "declaration-directories/" + filename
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
            export_explorer_data(declarations, args.export_explorer)
    except subprocess.CalledProcessError as error:
        # The child already prints its diagnostics; avoid repeating every module argument.
        raise SystemExit(error.returncode) from None
