# Declaration audit

A theorem with no recorded consumer can still be a useful result. Show the
evidence for keeping, generalizing or replacing a declaration in one catalog.

## Identify the declaration

The [catalog checks](../../scripts/check_declaration_catalog.py) verify exact
declaration names, completed source files and retained declaration kinds.
The [theorem audit](../../scripts/TheoremCatalog.lean) can still infer a
completed mention from a substring or a short name in prose. Derive review
flags from validated entries instead. Listing “A.fooBar” must not mark
“A.foo” complete. Report ambiguous short names without changing review status.

## Distinguish assumptions from axioms

The theorem catalog records transitive dependencies on standard, project and
other external axioms. A premise such as a positive scattering rate is not a
global axiom. Record explicit premises separately, including their use in later
parameters, the conclusion or the proof when known. Label a premise as physical
only with a documented interpretation. For a proposed generalization, recheck
the statement and proof without the premise; a usage count is not a proof.

## Connect evidence to decisions

A terminal theorem has no direct consumer among audited proof bodies. The
compiled-consumer list also counts references in source-backed definitions,
opaque bodies and theorem-valued projections. It does not certify that a
public API is unused downstream. For the same build and import scope, the
Explorer and catalog should agree on unresolved terminal results, single-consumer
helpers and direct wrappers, and show retained candidates separately for review.

Link each proposed replacement to both declarations and distinguish definitional
equality from a checked specialization. Neither implies that two concepts should
share a name. Compare definitions, hypotheses and module names with Mathlib and
the relevant literature. For example, a linear functional with `φ(1) = 1` need
not be positive, so this condition alone does not make it a state. Justify
distinct names or migrate callers and glossary entries to the canonical API.
Semantic decisions require human review; exact duplicate checks and rejection
of placeholder proofs remain separate.
