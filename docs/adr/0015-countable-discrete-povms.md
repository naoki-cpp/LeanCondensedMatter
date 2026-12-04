---
status: accepted
---

# Normalize countable discrete measurements pointwise

Countable strongly normalized positive effect families now construct the general measurable-space `POVM` via `POVM.ofEffects`. The event operator acts by the corresponding strong subseries. Hellinger–Toeplitz supplies continuity, and Dirac mixtures supply the scalar measures. Singleton effects recover the original family. Operator-norm summability is not required.

Born probabilities and PMFs are specializations of the general Born probability measure on a countable space with measurable singletons. General PVMs specialize by intersection of measurable events.

Evidence: [POVM](../../LeanCondensedMatter/Math/OperatorTheory/POVM/Basic.lean), [effect family constructor](../../LeanCondensedMatter/Math/OperatorTheory/POVM/DiscreteMeasure.lean), [Born probabilities](../../LeanCondensedMatter/QuantumTheory/POVM/Discrete.lean).
