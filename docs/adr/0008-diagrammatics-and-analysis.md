---
status: accepted
---

# Separate diagram combinatorics, physical amplitudes, and convergence

Put finite pairings, partitions, ordering, and component decomposition in generic combinatorics; Common diagrammatics owns statistics-independent diagram structure, while statistics-specific layers supply signs, fields, and physical amplitudes. Keep generic analytic obligations such as measurability, integrability, and finite-family factorization separate from formal identities.

Ordering and reindexing are semantic data whenever they determine crossing signs or component order, so consumers supply the relevant order and embeddings explicitly. Reusable theorem statements belong with the earliest owner of their meaning; one-use proof stages and model-specific transports remain local.

Combinatorial factorization alone establishes neither a physical amplitude nor convergence, evaluation, or a higher-point linked-cluster theorem. Those require separate consumer bridges and hypotheses. Permutation connected-cycle algebra is statistics-independent, while grand-partition constructions and the analytic obligations of Bose/Fermi occupation spaces belong in second quantization. Formal identities imply neither evaluation at `t = 1` nor convergence; bosonic convergence and fermionic finite-mode partition formulas remain statistics-specific endpoints.

Use the same quartic diagram data for two external legs and for general even external
arity. Keep the two-point Dyson and 1PI endpoints in `TwoPoint` and the signed
subset moment and cumulant identities in `LinkedCluster.SourceCumulants`. The
generic event order knows neither arity nor statistics; even-width leg order, vacuum decomposition,
and multilinear event products belong to combinatorics. Ordered-simplex cuts belong to analysis.

Evidence: [connected-decomposition mathematics](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/ConnectedDecomposition.lean), [stable finite event order](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEvents.lean), [internal-line 1PI restriction](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/TwoPoint.lean), [time-ordered vertex products](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEventProduct.lean), and [analytic linked-cluster endpoint](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Analytic.lean).
