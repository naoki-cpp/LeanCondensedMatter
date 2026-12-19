from __future__ import annotations

import json
from collections import Counter
from collections.abc import Iterator

from architecture_audit_common import (
    finish_audit,
    lean_imports,
    module_matches_prefix,
    repository_root,
)

ROOT = repository_root(__file__)
SPEC = ROOT / "scripts" / "architecture" / "source_contracts.json"

CONTRACT_FIELDS = {
    "requiredFiles": ("id", "paths"),
    "requiredImports": ("id", "path", "modules"),
    "exactImports": ("id", "path", "modules"),
    "forbiddenImports": ("id", "path", "modules"),
    "forbiddenImportPrefixes": ("id", "path", "prefixes"),
}


def load_spec() -> dict[str, object]:
    raw = json.loads(SPEC.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("source contract specification must be a JSON object")
    return raw


def validate_string_list(
    errors: list[str], category: str, contract_id: str, field: str, value: object
) -> None:
    if not isinstance(value, list) or not all(isinstance(item, str) and item for item in value):
        errors.append(
            f"source contract `{contract_id}` in `{category}` requires `{field}` to be a list of nonempty strings"
        )


def validate_spec(errors: list[str], raw: dict[str, object]) -> None:
    unknown = sorted(set(raw) - set(CONTRACT_FIELDS))
    for key in unknown:
        errors.append(f"unknown source contract category `{key}`")

    seen_ids: set[str] = set()
    for category, required_fields in CONTRACT_FIELDS.items():
        contracts = raw.get(category, [])
        if not isinstance(contracts, list):
            errors.append(f"source contract category `{category}` must be a list")
            continue
        for index, contract in enumerate(contracts):
            if not isinstance(contract, dict):
                errors.append(f"source contract `{category}` item {index} must be an object")
                continue
            missing = [field for field in required_fields if field not in contract]
            allowed = set(required_fields)
            if category == "forbiddenImportPrefixes":
                allowed.add("exceptPrefixes")
            extra = sorted(set(contract) - allowed)
            if missing:
                errors.append(
                    f"source contract `{category}` item {index} is missing fields: {', '.join(missing)}"
                )
            if extra:
                errors.append(
                    f"source contract `{category}` item {index} has unknown fields: {', '.join(extra)}"
                )
            if missing:
                continue

            contract_id = contract["id"]
            if not isinstance(contract_id, str) or not contract_id:
                errors.append(f"source contract `{category}` item {index} has invalid `id`")
                continue
            if contract_id in seen_ids:
                errors.append(f"duplicate source contract id `{contract_id}`")
            seen_ids.add(contract_id)

            if "path" in required_fields:
                path = contract["path"]
                if not isinstance(path, str) or not path:
                    errors.append(f"source contract `{contract_id}` requires a nonempty `path`")
            for field in sorted(allowed - {"id", "path"}):
                if field in contract:
                    validate_string_list(errors, category, contract_id, field, contract[field])
            exceptions = contract.get("exceptPrefixes")
            if category == "forbiddenImportPrefixes" and isinstance(exceptions, list):
                for prefix in exceptions:
                    if isinstance(prefix, str) and isinstance(contract["prefixes"], list) and not any(
                        isinstance(parent, str) and prefix.startswith(parent + ".")
                        for parent in contract["prefixes"]
                    ):
                        errors.append(
                            f"source contract `{contract_id}` exception `{prefix}` "
                            "must be a strict descendant of a forbidden prefix"
                        )


def check_required_files(errors: list[str], raw: dict[str, object]) -> None:
    for contract in raw.get("requiredFiles", []):
        contract_id = contract["id"]
        for relative in contract["paths"]:
            path = ROOT / relative
            if not path.is_file():
                errors.append(f"source contract `{contract_id}` missing file: {relative}")


def required_import_violations(contract: dict, imports: tuple[str, ...]) -> Iterator[str]:
    imported = set(imports)
    for module in contract["modules"]:
        if module not in imported:
            yield f"must import `{module}`"


def exact_import_violations(contract: dict, imports: tuple[str, ...]) -> Iterator[str]:
    expected, actual = set(contract["modules"]), set(imports)
    for module in sorted(expected - actual):
        yield f"is missing `{module}`"
    for module in sorted(actual - expected):
        yield f"imports unexpected `{module}`"
    for module, count in sorted(Counter(imports).items()):
        if count > 1:
            yield f"imports `{module}` {count} times"


def forbidden_import_violations(contract: dict, imports: tuple[str, ...]) -> Iterator[str]:
    for module in contract["modules"]:
        if module in imports:
            yield f"must not import `{module}`"


def forbidden_prefix_violations(contract: dict, imports: tuple[str, ...]) -> Iterator[str]:
    for imported in imports:
        if any(module_matches_prefix(imported, prefix) for prefix in contract.get("exceptPrefixes", [])):
            continue
        for prefix in contract["prefixes"]:
            if module_matches_prefix(imported, prefix):
                yield f"must not import `{imported}` from forbidden prefix `{prefix}`"


def check_import_contracts(errors: list[str], raw: dict[str, object]) -> None:
    for category, violations in (
        ("requiredImports", required_import_violations),
        ("exactImports", exact_import_violations),
        ("forbiddenImports", forbidden_import_violations),
        ("forbiddenImportPrefixes", forbidden_prefix_violations),
    ):
        for contract in raw.get(category, []):
            label = f"source contract `{contract['id']}`"
            relative = contract["path"]
            path = ROOT / relative
            if not path.is_file():
                errors.append(f"{label} missing import owner: {relative}")
                continue
            errors.extend(f"{label}: {relative} {message}"
                          for message in violations(contract, lean_imports(path)))


def main() -> int:
    errors: list[str] = []
    try:
        raw = load_spec()
    except (OSError, TypeError, ValueError, json.JSONDecodeError) as error:
        errors.append(f"invalid source contract specification: {error}")
    else:
        validate_spec(errors, raw)
        if not errors:
            check_required_files(errors, raw)
            check_import_contracts(errors, raw)

    return finish_audit(
        errors,
        failure_heading="Declarative source contract audit failed:",
        success_message="Declarative source contract audit passed.",
    )


if __name__ == "__main__":
    raise SystemExit(main())
