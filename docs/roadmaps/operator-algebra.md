# Operator analysis (Track C)

Assume complex Hilbert spaces unless otherwise noted.

## Quadratic normalization

For `H² = E² I` and `E ≠ 0`, the [normalized operator](../../LeanCondensedMatter/Math/RingTheory/Idempotents/Involution.lean)
`Q = H/E` is an involution. Over a field of characteristic other than two,
`(I ± Q)/2` are complementary idempotents on which `εI + H` acts by `ε ± E`.
Their sum is the identity even for arbitrary `Q`, but idempotence uses `Q² = I`.
`Algebra.involution_half_sums_completeOrthogonalIdempotents` assumes pairwise
opposite involutions and completeness. Algebraic orthogonality means zero cross
products; Hilbert-space orthogonal projections also require self-adjointness.

## Fixed-sign commutator algebra

[`ScalarExchange.qCommutator`](../../LeanCondensedMatter/Math/Algebra/QCommutator.lean)
is `AB − ζ BA` in an associative algebra over a commutative ring. At `ζ = 1`
it gives Mathlib's ordinary Lie bracket. The [Fock exchange algebra](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/ExchangeAlgebra.lean)
uses `Statistics.zetaInt` over ℂ to select the commutator or anticommutator.

## Infinite sums and spectral analysis

[Finite-support product sums](../../LeanCondensedMatter/Math/Analysis/InfiniteSum/FinsuppProduct.lean)
and [normalization of real weights](../../LeanCondensedMatter/Math/Analysis/InfiniteSum/Normalization.lean)
supplement Mathlib's reindexing and summable-family tools.
For a [compact self-adjoint operator](../../LeanCondensedMatter/Math/OperatorTheory/Spectral/EigenvectorFamily.lean),
the nonzero eigenvalues are at most countable with finite multiplicities.
Their eigenvectors span the kernel's orthogonal complement after closure.
Completing with the kernel gives a Hilbert basis, not necessarily countable.

## Trace class

For bounded `T`, let `|T| = (T†T)^(1/2)`. [Polar decomposition](../../LeanCondensedMatter/Math/OperatorAlgebra/Polar.lean)
(`ContinuousLinearMap.exists_polarPartialIsometry`) gives a contraction `U` with
`UU†U = U`, `U|T| = T` and `U†T = |T|`. These identities do not fix the
initial and final projections as in [Nayak, Corollary 2.2](https://arxiv.org/pdf/1707.04378#page=5):
on a nonzero space, both `U = 0` and `U = I` work for `T = 0`.

[`ContinuousLinearMap.IsTraceClass`](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/General.lean)
requires `CFC.sqrt (CFC.abs T)` to be Hilbert–Schmidt. Its squared Hilbert–Schmidt norm is
`‖T‖₁ = ∑ᵢ ⟨eᵢ, |T| eᵢ⟩` in any Hilbert basis. The trace sums the diagonal
of `T` absolutely; it equals `‖T‖₁` for positive `T`.

For [compact self-adjoint T](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Spectral.lean),
trace class is equivalent to absolute eigenvalue summability with multiplicity.
`IsTraceClass.hasSum_eigenvalues_realTrace` sums the eigenvalues; their absolute
values sum to `‖T‖₁`. This criterion fails for nonnormal operators: on a Hilbert basis
of pairs `(eₙ,fₙ)`, `n ≥ 1`, the Hilbert–Schmidt map `T eₙ = fₙ/n`, `T fₙ = 0`
satisfies `T² = 0` yet `|T| eₙ = eₙ/n` gives a divergent harmonic sum.

[`traceClassSubmodule`](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Ops.lean)
is a two-sided ideal with linear trace. The trace norm is adjoint-invariant
and subadditive. `traceNorm_comp_right_le` gives `‖TW‖₁ ≤ ‖W‖ ‖T‖₁`, hence
the left bound by adjunction. Cyclicity gives `Tr(UTU†) = Tr T` for `U†U = I`.
Trace-norm topology, finite-rank density, completeness (R026) and the broader
Schatten hierarchy remain open.

## Hilbert--Schmidt operators

[Hilbert–Schmidt membership](../../LeanCondensedMatter/Math/OperatorAlgebra/Ideals/HilbertSchmidt.lean)
means `∑ᵢ ‖T eᵢ‖² < ∞` in one, equivalently every, Hilbert basis. The squared
norm and pairing `innerHS` are basis independent on this class. Such operators
are compact, and the class is closed under adjoint and bounded composition.

[Factorization](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Trace.lean)
characterizes trace class by `T = A†B` with Hilbert–Schmidt factors.
`traceNorm_le_sqrt_normSq_mul_of_factorization` gives `‖T‖₁ ≤ ‖A‖₂ ‖B‖₂`;
one can choose `‖A‖₂² = ‖B‖₂² = ‖T‖₁`.

## Fredholm determinant

The [Fredholm roadmap](fredholm-determinant.md) separates the proved product
for absolutely summable diagonal data from the general trace-class target (R027).

## Functional calculus and bounded Dyson theory

The [functional calculus](../../LeanCondensedMatter/Math/OperatorTheory/Spectral/FunctionalCalculus.lean)
acts on eigenvectors. For compact self-adjoint operators, continuous functions
vanishing at zero [preserve compactness](../../LeanCondensedMatter/Math/OperatorAlgebra/Ideals/Compact.lean).

### Bounded Dyson series

In a complex Banach algebra, [`Dyson.BoundedInteraction`](../../LeanCondensedMatter/Math/Analysis/Dyson/Series.lean)
assumes `‖1‖ ≤ 1`, `M ≥ 0` and `‖V(t)‖ ≤ M` on `[0,β]`.
For fixed `λ ∈ ℂ` and `0 ≤ t ≤ β`, the term bound `(‖λ‖Mt)ⁿ/n!` gives uniform convergence.

Boundedness alone does not ensure measurability. Lean assigns zero to
nonintegrable interval integrals.

`Dyson.ContinuousBoundedInteraction` adds global continuity of `V`. The series
then solves [`U(t) = I − λ ∫₀ᵗ V(s)U(s) ds`](../../LeanCondensedMatter/Math/Analysis/Dyson/Volterra.lean)
and equals [`exp(−tλK)`](../../LeanCondensedMatter/Math/Analysis/Dyson/EvolutionProperties.lean)
for constant `V = K`. For `β ≥ 0`, any two continuous solutions on `[0,β]`
agree: subtracting their equations cancels `I`, so uniqueness alone uses
the continuity and bound on `V` but not the estimate on `‖1‖`.

## Domain-aware and completed-space analysis

**Products.** [`LinearPMap.compOnNaturalDomain`](../../LeanCondensedMatter/Math/LinearAlgebra/LinearPMap/Composition.lean)
restricts the inner map before applying Mathlib's `LinearPMap.comp`:
`D(AB) = {x ∈ D(B) | Bx ∈ D(A)}`. See [Teschl, 2nd ed., §2.2](https://radon.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=78).

**Completed Fock space.** [Diagonal operators with real weights](../../LeanCondensedMatter/SecondQuantization/Common/CompletedSpace/DiagonalAnalytic.lean)
are self-adjoint on maximal domains. CAR ladders are bounded; the closed,
densely defined [bosonic ladders](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/LadderAnalytic.lean)
are mutual adjoints. Both [equal-mode mixed products](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/ProductDomain.lean)
have the single-mode number-operator domain. [Finite quartic sums](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/Quartic.lean)
intersect vertex domains, including intermediate ladder conditions. Finite support
gives density and agreement with algebraic actions, not a graph-core
or self-adjointness result for the sum.

**Real time (R053).** The [unbounded package](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded.lean)
uses [nonreal resolvents and the Cayley transform](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/BoundedResolvent.lean)
and [bounded resolvent approximations](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventApproximation.lean).
[`unitaryGroupGenerator_isSelfAdjoint`](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/UnitaryGenerator.lean)
takes a strongly continuous unitary group. The [Stone evolution](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventEvolution.lean)
is inverse to this construction, including the generator domain
(`unitaryGroupGenerator_stoneEvolutionUnitaryGroup` and
`stoneEvolutionUnitaryGroup_unitaryGroupGenerator`). The vector Laplace formulas
for `(z − A)⁻¹` use positive time above the real axis and negative time below
(`nonrealResolvent_apply_eq_laplace_integral` and
`nonrealResolvent_apply_eq_laplace_integral_neg_time`).

**Equilibrium (R013).** [`DensityOperator.normalizePositive`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Basic.lean)
normalizes any nonzero positive trace-class operator. For bounded `Kβ` acting
on a Hilbert basis by `exp(−β Eᵢ)` with real `β,Eᵢ`,
`ContinuousLinearMap.isTraceClass_iff_summable_diagonal_weights` equates trace
class with Boltzmann summability. Under that hypothesis,
[`heatTrace_eq_eigenbasisPartitionFunction_of_basis_action`](../../LeanCondensedMatter/QuantumTheory/Gibbs/HeatOperator.lean)
gives `Tr Kβ = Z`; on a nonempty basis
`inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op` identifies
`Kβ/Z` with the [pure-point Gibbs density](quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy).

**Open work.**

- **Functional calculus.** For self-adjoint `H ≥ m I` on `D(H)`, construct
  `f(H)` for bounded continuous functions on the spectrum, preserving
  self-adjointness for real `f` and positivity for `f ≥ 0`. Alternatively, construct the
  heat semigroup directly, not by formal substitution in real time.
- **Heat operator.** For `β > 0`, prove `0 ≤ Kβ = exp(−βH) ≤ exp(−βm) I`
  and `Kβ ≠ 0` on a nonzero space. Show `Kβ v = exp(−βE) v` for `v ∈ D(H)`
  with `Hv = Ev`, and agreement with `gibbsOp` when `H` is bounded.
- **Heat trace.** If `(H − aI)⁻¹` is compact for `a < m`, use its zero kernel
  and self-adjointness to obtain a Hilbert eigenbasis of `H`. Each eigenvalue
  `r` of the inverse gives energy `a + 1/r` with the same finite multiplicity.
  Counting repetitions, apply the existing trace criterion when `β Eₙ ≥ p log n`
  eventually for some `p > 1`. Compact resolvent alone does not suffice:
  `Eₙ = log(n+1)`, `n ≥ 1`, gives a divergent partition sum at `β = 1`.
- Develop the required form-domain and finite-energy assumptions for noncommuting
  competitors. `EigenbasisGibbsEnergyIntegrable` controls only the Gibbs weights.
- Characterize mixed-mode and quartic product domains by explicit weights,
  control interacting Hamiltonians beyond finite sums, and justify completed
  interacting Dyson expansions and infinite-volume or thermodynamic limits.
