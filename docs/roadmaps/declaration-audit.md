# Declaration audit

A theorem with no recorded consumer can still be a useful result. Show the
evidence for keeping, generalizing or replacing a declaration in one catalog.

## Identify the declaration

Match completed results and retained APIs by fully qualified name, never by
substring. Accept a short name only if it identifies one declaration. Report
missing names and list candidates for ambiguous ones without changing review
status. A shared short name must not remove two results from the review queue.

## Distinguish assumptions from axioms

The theorem catalog records transitive dependencies on standard, project and
other external axioms. A premise such as a positive scattering rate is not a
global axiom. Record explicit premises separately, including their use in later
parameters, the conclusion or the proof when known. Label a premise as physical
only with a documented interpretation. For a proposed generalization, recheck
the statement and proof without the premise; a usage count is not a proof.

## Connect evidence to decisions

A terminal theorem is not used by another audited proof, but a compiled
definition or opaque declaration can still use it. Link the theorem to each such
consumer or explain its exclusion. For the same build and import scope, the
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
