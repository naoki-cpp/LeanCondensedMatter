# Operator analysis (Track C)

Track C supplies mathematical results for quantum theory, transport and second quantization.
Operator statements below use a complex Hilbert space unless otherwise noted.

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
`UU†U = U`, `U|T| = T` and `U†T = |T|`. The API does not assert
uniqueness or specify the initial and final projections identified in
[Nayak, Corollary 2.2](https://arxiv.org/pdf/1707.04378#page=5).

[`ContinuousLinearMap.IsTraceClass`](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/General.lean)
means that `CFC.sqrt (CFC.abs T)` is Hilbert–Schmidt. Its squared Hilbert–Schmidt
norm is the trace norm `‖T‖₁ = ∑ᵢ ⟨eᵢ, |T| eᵢ⟩` in any Hilbert basis. The
complex trace sums the diagonal of `T` itself absolutely. For positive `T`
it equals the trace norm. For [compact self-adjoint T](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Spectral.lean),
trace class is equivalent to absolute eigenvalue summability with multiplicity.
`IsTraceClass.hasSum_eigenvalues_realTrace` gives the real trace; summing absolute
eigenvalues gives the trace norm. This is not a criterion for general nonnormal operators.

[Ideal operations](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Ops.lean)
include `traceClassSubmodule`, linear trace, adjoint invariance of the norm, the
triangle inequality and closure under bounded multiplication on either side.
`traceNorm_comp_right_le` gives `‖TW‖₁ ≤ ‖W‖ ‖T‖₁`; the left estimate follows
by taking adjoints. Cyclicity for a trace-class factor and a bounded factor gives
`Tr(UTU†) = Tr T` when `U†U = I`. Trace-norm topology, finite-rank density,
completeness (R026) and the broader Schatten hierarchy remain open.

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

[`Dyson.BoundedInteraction`](../../LeanCondensedMatter/Math/Analysis/Dyson/Series.lean)
requires `‖1‖ ≤ 1`, `M ≥ 0` and `‖V(t)‖ ≤ M` on `[0,β]` for factorial estimates
and summability. `Dyson.ContinuousBoundedInteraction` adds global continuity,
not a global bound. The [Volterra theory](../../LeanCondensedMatter/Math/Analysis/Dyson/Volterra.lean)
gives uniqueness under its continuity and interval hypotheses; a
[constant generator](../../LeanCondensedMatter/Math/Analysis/Dyson/EvolutionProperties.lean)
recovers the exponential for nonnegative time.

## Domain-aware and completed-space analysis

**Products.** [`LinearPMap.compOnNaturalDomain`](../../LeanCondensedMatter/Math/LinearAlgebra/LinearPMap/Composition.lean)
restricts the inner map before applying Mathlib's `LinearPMap.comp`:
`D(AB) = {x ∈ D(B) | Bx ∈ D(A)}`. See [Teschl, 2nd ed., §2.2](https://radon.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=78).

**Completed Fock space.** [Diagonal operators](../../LeanCondensedMatter/SecondQuantization/Common/CompletedSpace/DiagonalAnalytic.lean)
with real weights are self-adjoint on their maximal domains. Completed CAR
operators are bounded. The closed, densely defined [bosonic ladders](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/LadderAnalytic.lean)
are mutual adjoints. Both [equal-mode mixed products](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/ProductDomain.lean)
have the single-mode number-operator domain. [Finite quartic sums](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/Quartic.lean)
use the intersection of the specified vertex domains, retaining each intermediate
ladder condition. Finite-support vectors give density and agreement with algebraic
actions, not by themselves a graph-core or self-adjointness theorem for the sum.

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

**Equilibrium (R013).** At fixed `β > 0`, [`DensityOperator.normalizePositive`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Basic.lean)
normalizes a supplied nonzero positive trace-class operator `Kβ`. For
`Kβ bᵢ = exp(−β Eᵢ) bᵢ` on a Hilbert basis,
`ContinuousLinearMap.isTraceClass_iff_summable_diagonal_weights` equates trace
class with Boltzmann summability. For such trace-class data,
[`heatTrace_eq_eigenbasisPartitionFunction_of_basis_action`](../../LeanCondensedMatter/QuantumTheory/Gibbs/HeatOperator.lean)
identifies the trace with the partition sum. For a nonempty basis and summable
weights, `inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op` identifies
the normalized operator with the pure-point density.
The [Gibbs roadmap](quantum-theory-foundations.md#gibbs-states-and-helmholtz-free-energy)
gives a fixed-temperature growth test and separates the proved distributional
variational principle from arbitrary quantum competitors.

**Open work.**

- Construct `exp(−βH)` for lower-bounded self-adjoint `H` via domain-aware
  functional calculus or a heat semigroup, not formal substitution in real time.
  Compact resolvent alone is insufficient for trace class: a diagonal spectrum
  `Eₙ = log(n+1)`, `n ≥ 1`, gives a divergent partition sum at `β = 1`.
- Develop the required form-domain and finite-energy assumptions for noncommuting
  competitors. `EigenbasisGibbsEnergyIntegrable` controls only the Gibbs weights.
- Characterize mixed-mode and quartic product domains by explicit weights,
  control interacting Hamiltonians beyond finite sums, and justify completed
  interacting Dyson expansions and infinite-volume or thermodynamic limits.
