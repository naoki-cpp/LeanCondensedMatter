---
status: accepted
---

# Assign modules by semantic responsibility

Place reusable results in the earliest layer whose semantic concepts determine them, and state them in those terms rather than in a consumer's coordinates. Generic mathematics and quantum-state/response foundations remain upstream; Common owns statistics-independent constructions, with Fermionic and Bosonic realizations downstream.

Treat module boundaries as semantic contracts, not proof stages: keep independently meaningful laws and public endpoints with their owners, while one-use proof routes and aliases remain private or inline. Keep an umbrella only when it names a coherent package or groups related leaves; remove a single-child forwarder and have consumers import the canonical owner.

Use explicit downstream adapters at representation boundaries. This trades adapter code for acyclic dependencies, narrower imports, and shared semantic laws.

Evidence: [layer graph](../../scripts/architecture/second_quantization.json), [second-quantization architecture](../architecture/second-quantization.md), [flux balance laws and current representations](../../LeanCondensedMatter/Math/Analysis/ConservationLaw/FluxBalanceLaw.lean), [Heisenberg evolution](../../LeanCondensedMatter/QuantumTheory/Dynamics/ConservationLaw.lean), [general symmetric-product Lie balance](../../LeanCondensedMatter/Math/Algebra/SymmetrizedProduct.lean), [fermionic `dΓ` Lie homomorphism](../../LeanCondensedMatter/SecondQuantization/Fermionic/Algebra/AlgebraicFock/SecondQuantization.lean), [labelled vertex diagrams](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/VertexDiagram.lean), [stable finite event order](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEvents.lean), [quartic diagram data](../../LeanCondensedMatter/SecondQuantization/Common/Diagrammatics/QuarticDiagram.lean), [fermionic source cumulants](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/SourceCumulants.lean), [exchange-weighted pairing bridge](../../LeanCondensedMatter/Math/Combinatorics/Permutation/PairingBridge.lean), [generic first-pair recurrence](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/FirstPairRecursion.lean), and [conventions](../conventions.md).
