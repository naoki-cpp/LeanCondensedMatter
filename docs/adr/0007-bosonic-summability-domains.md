---
status: accepted
---

# Make bosonic thermal summability a domain condition

A nonempty finite bosonic mode set still has infinitely many occupation configurations because each mode admits arbitrary natural-number occupation. Therefore finite-mode bosonic thermal theory uses an explicit summability domain rather than the finite-configuration trace argument available to finite-mode fermions.

`grandCanonicalGibbsDomain ε β μ` specializes `Finsupp.summableDiagonalTraceDomain` to the shifted free-heat operator, while `Finsupp.summableDiagonalTraceRatioLinear` supplies the state-independent partial linear trace ratio. The bosonic ordered-product summability proof establishes membership in that domain directly,
and finite-sum expectation identities use the common linear map. The linear functional
`grandCanonicalGibbsExpectation ε β μ hs` requires convergence of the free partition
sum and accepts elements of the weighted diagonal domain. The ordered-product
theorem supplies membership for each finite field word. The formal Dyson series
requires a membership proof at each order at β. These proofs give no convergence
claim in the coupling.

Algebraic thermal statements retain explicit membership proofs independently of the completed-space realization. Linear closure does not imply closure under operator products or integrals. Those operations, and any later boundedness or trace-class interpretation, need separate analytic justification.

[Occupation moments](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/OccupationMoments.lean) distinguish the exact unnormalized sum for one mode from polynomial bounds on the total particle number. Ordered products use the latter, not the one-mode value.

`Bosonic.Algebra.LadderTraceCyclicity` owns occupation reindexing without Gibbs or KMS hypotheses; [KMS first-pair recurrence](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/BlochDeDominicis/FreeFirstPair.lean) uses reindexing for the thermal rotation and then applies the CCR. Occupation inequalities stay in `Bosonic.Algebra.Occupation`; quartic pointwise bounds stay in `Algebra.ParticleNumberCharge`. `InteractionExpansion` obtains domain membership from the ordered-product theorem. For any mode set, partition summability controls each finite ladder word but not convergence in the coupling.

Evidence: [summability domain and expectation](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/GrandCanonicalGibbs.lean), [occupation algebra](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/Occupation.lean), [quartic coefficient bound](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/ParticleNumberCharge.lean), [field-interaction Gibbs adapter](../../LeanCondensedMatter/SecondQuantization/Bosonic/Perturbation/InteractionExpansion.lean), and [bosonic thermal boundary](../roadmaps/thermal-expectation-architecture.md).
