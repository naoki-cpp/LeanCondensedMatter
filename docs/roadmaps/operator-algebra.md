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

For a finite family of nonzero self-adjoint orthogonal idempotents with cardinality
equal to the dimension, [`OrthogonalIdempotents.exists_orthonormalBasis_rankOne`](../../LeanCondensedMatter/Math/FunctionalAnalysis/InnerProductSpace/HilbertBasis.lean)
selects a unit vector in each range. Mathlib's `OrthonormalBasis.mk` and
`LinearIndependent.span_eq_top_of_card_eq_finrank'` give a basis with the original labels.
The rank-one identities hold independently of the phase choices.

## Fixed-sign commutator algebra

[`ScalarExchange.qCommutator`](../../LeanCondensedMatter/Math/Algebra/QCommutator.lean)
is `AB − ζ BA` in an associative algebra over a commutative ring. At `ζ = 1`
it gives Mathlib's ordinary Lie bracket. The [exchange algebra](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/ExchangeAlgebra.lean)
uses `Statistics.zetaInt` over ℂ to select the commutator or anticommutator.
For [labelled ladder operators](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/LadderExchange.lean),
the reverse mixed bracket is −ζ times the forward one with labels swapped; no separate exchange axiom is needed.

## Infinite sums and spectral analysis

A [compact self-adjoint operator](../../LeanCondensedMatter/Math/OperatorTheory/Spectral/EigenvectorFamily.lean)
has at most countably many nonzero eigenvalues, each of finite multiplicity.
The corresponding eigenvectors span the kernel's orthogonal complement after
closure. `exists_diagonal_hilbertBasis` adds a basis of the kernel, which need
not be countable.

[Finite-support product sums](../../LeanCondensedMatter/Math/Analysis/InfiniteSum/FinsuppProduct.lean)
and [normalization of real weights](../../LeanCondensedMatter/Math/Analysis/InfiniteSum/Normalization.lean)
supplement Mathlib's summable-family tools.

## Trace class

A bounded operator `T` is [trace class](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/General.lean)
exactly when the square root of `|T| = (T†T)^(1/2)` is Hilbert–Schmidt.
The trace norm is the squared Hilbert–Schmidt norm of that square root.

For `ContinuousLinearMap.IsTraceClass` operators,
`‖T‖₁ = ∑ᵢ ⟨eᵢ, |T| eᵢ⟩` in any Hilbert basis. The [trace](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Trace.lean)
sums the diagonal of `T` absolutely and equals `‖T‖₁` for positive `T`.
All trace-class operators are compact.

[`traceClassSubmodule`](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Ops.lean)
is a two-sided ideal with linear trace. The trace norm is adjoint-invariant
and subadditive. `traceNorm_comp_right_le` gives `‖TW‖₁ ≤ ‖W‖ ‖T‖₁`, hence
the left bound by adjunction. Cyclicity gives `Tr(UTU†) = Tr T` for `U†U = I`.

[Polar decomposition](../../LeanCondensedMatter/Math/OperatorAlgebra/Polar.lean)
(`ContinuousLinearMap.exists_polarPartialIsometry`) gives a contraction `U` with
`UU†U = U`, `U|T| = T` and `U†T = |T|`. Its initial projection `U†U` is onto
the closure of the range of `|T|`; its final projection `UU†` is onto the
closure of the range of `T`, as in [Nayak, Corollary 2.2](https://arxiv.org/pdf/1707.04378v2#page=5).
`ContinuousLinearMap.eq_of_polarFactorization` gives uniqueness once the factor
vanishes on the orthogonal complement of the initial space. The product identities
alone allow both `U = 0` and `U = I` for `T = 0` on a nonzero Hilbert space.
The closures are essential: on ℓ² indexed by positive integers, the diagonal
operator `T eₙ = eₙ/n` has dense range but cannot reach the vector `(1/n)ₙ`.

**Open work.** Equip the ideal with the trace norm rather than the inherited
operator norm. Approximate each `T` in trace norm by finite-rank maps, for
example by truncating the eigenbasis expansion of `|T|` before applying `U`.
Prove completeness separately. The broader Schatten hierarchy remains open.

### Compact self-adjoint trace criterion

For [compact self-adjoint `T`](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Spectral.lean),
trace class is equivalent to absolute eigenvalue summability with multiplicity.
`IsTraceClass.hasSum_eigenvalues_realTrace` sums the eigenvalues; their absolute
values sum to `‖T‖₁`. This criterion fails for nonnormal operators: on a Hilbert basis
of pairs `(eₙ,fₙ)`, `n ≥ 1`, the Hilbert–Schmidt map `T eₙ = fₙ/n`, `T fₙ = 0`
satisfies `T² = 0` yet `|T| eₙ = eₙ/n` gives a divergent harmonic sum.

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

In a complex Banach algebra, assume `‖1‖ ≤ 1` and `‖V(t)‖ ≤ M` on `[0,β]`.
For fixed `λ ∈ ℂ` and `0 ≤ t ≤ β`, the term bound `(‖λ‖Mt)ⁿ/n!` gives uniform convergence.

Boundedness alone does not ensure measurability. Lean assigns zero to
nonintegrable interval integrals.

If `V` is continuous on `[0,β]`, compactness supplies the bound. The
[series](../../LeanCondensedMatter/Math/Analysis/Dyson/Series.lean)
then solves [`U(t) = I − λ ∫₀ᵗ V(s)U(s) ds`](../../LeanCondensedMatter/Math/Analysis/Dyson/Volterra.lean)
and equals [`exp(−tλK)`](../../LeanCondensedMatter/Math/Analysis/Dyson/EvolutionProperties.lean)
for constant `V = K`. For `β ≥ 0`, any two continuous solutions on `[0,β]`
agree. Uniqueness uses continuity of `V` alone.

For the [interaction picture](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/TimeDependent.lean),
operator-norm continuity on `[0,t]` suffices for the integral equation.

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

**Open work on Fock space.** Characterize mixed-mode and quartic product
domains by explicit weights. Control interacting Hamiltonians beyond finite
sums and justify completed Dyson expansions and thermodynamic limits.

## Stone evolution and nonreal resolvents

For a self-adjoint operator `A`, [Stone evolution](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventEvolution.lean)
gives a strongly continuous unitary group `U(t) = exp(−itA)`.
The generator domain consists exactly of the vectors whose orbits are
differentiable at zero, with `Ax = i (d/dt) U(t)x|ₜ₌₀` on that domain.
[`unitaryGroupGenerator_isSelfAdjoint`](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/UnitaryGenerator.lean)
and the inverse identities `unitaryGroupGenerator_stoneEvolutionUnitaryGroup`
and `stoneEvolutionUnitaryGroup_unitaryGroupGenerator` identify the two
constructions. The [bounded resolvent approximations](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventApproximation.lean)
use [nonreal resolvents](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/BoundedResolvent.lean).

For `R(z) = (zI − A)⁻¹`, the vectorwise Laplace formulas are

- `Im z > 0`: `R(z)x = −i ∫₀^∞ exp(izt) U(t)x dt`
  (`nonrealResolvent_apply_eq_laplace_integral`);
- `Im z < 0`: `R(z)x = i ∫₀^∞ exp(−izt) U(−t)x dt`
  (`nonrealResolvent_apply_eq_laplace_integral_neg_time`).

## Heat operators and Gibbs states

For a self-adjoint partial operator with
`Re ⟪x, Hx⟫ ≥ m ‖x‖²` on its original domain, the
[positive resolvent](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/LowerResolvent.lean)
`R = (H − aI)⁻¹` for `a < m` satisfies `‖R‖ ≤ (m − a)⁻¹`.
[Nonnenmacher and Léautaud, *Introduction to Spectral Theory*, Eq. (4.3.9)](https://leautaud.perso.math.cnrs.fr/files/spectral-theory-2026.pdf)
identifies the closure of the shifted range. With `a = m − 1`, the
[heat operator](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/Heat.lean)
`LinearPMap.heatOperator` uses bounded real continuous functional calculus on
`R`. Its function is `exp(−β(a + 1/r))` for `r > 0` and zero at
`r = 0`, using Mathlib's smooth extension of `exp(−1/r)`. For `β > 0`,
`0 ≤ Kβ ≤ exp(−βm) I`; `Kβ` is nonzero on a nontrivial space, acts by
`exp(−βE)` on each domain eigenvector, and `Kβ Kγ = K(β+γ)` at positive
times. A Hilbert eigenbasis is not assumed. The pinned Mathlib has bounded
continuous functional calculus but no general calculus for `LinearPMap`;
this construction only needs the bounded one and does not invoke Stone
evolution, a spectral measure for `H`, or an unbounded exponential series.
`LinearPMap.heatOperator_eq_cfc_lowerResolvent` allows any anchor strictly
below a certified lower bound. For `b ≤ a` the first resolvent identity sends
`r ↦ r / (1 + (a − b)r)` (Teschl, §2.4, Eq. (2.81)); the mapped coordinate
`r'` satisfies `b + 1/r' = a + 1/r` for `r > 0` and sends zero to zero.
In particular, `LinearPMap.heatOperator_eq_of_formLowerBound` shows that the chosen lower bound does not
change the heat operator.

`LinearPMap.tendsto_heatOperator_apply_zero` proves `Kβ x → x` as
`β ↓ 0`, for every vector. Multiplying `Kβ − I` by the lower resolvent
controls the multiplier in norm on the original dense domain; a local uniform
bound on `Kβ` then extends convergence to every vector (Engel and Nagel,
Prop. I.5.3(c)). The family is continuous in operator norm at strictly
positive times, so its vector orbits are continuous on the entire closed time
ray. At zero, `LinearPMap.continuousWithinAt_heatOperator_zero_iff` gives the
exact norm criterion: `0 ∉ σ(R)`, for any permitted anchor. If zero belongs
to the resolvent spectrum, the heat multiplier there equals zero, giving
`‖Kβ − I‖ ≥ 1` for every `β > 0` even though zero is not a resolvent
eigenvalue. Compare Engel and Nagel, Thm. I.3.7, for the general
bounded-generator distinction.

`LinearPMap.tendsto_heatOperator_differenceQuotient_zero_iff` identifies the
strong generator exactly: `(Kₜx − x)/t` converges as `t ↓ 0` if and only if
`x ∈ D(H)`, and its limit is `−Hx` (Engel and Nagel, Def. II.1.2).
The forward proof bounds the difference-quotient residual after the lower
resolvent and obtains a norm error estimate after a second resolvent factor.
For the converse the quotient commutes with the resolvent (R); if its strong
limit on `x` is `v`, the already known derivative at `Rx` gives
`Rv = −x − aRx`, so `x` lies in the original domain, the range of `R`.
No differentiability of arbitrary Hilbert vectors or general Borel calculus
is asserted.

When a bounded operator `B` agrees with `H` on its domain,
`LinearPMap.heatOperator_eq_cfc_of_boundedRealization` identifies the result
with the bounded calculus `cfc (E ↦ exp(−β E)) B`, the definition of
`QuantumTheory.gibbsOp`, without a pure-point or finite-dimensional hypothesis.

If `R` is compact for any one `a < m`, its nonzero eigenvectors give a
[Hilbert basis of domain eigenvectors](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/CompactResolvent.lean)
of `H` with energies `a + 1/r` (Nonnenmacher and Léautaud, Prop. 5.7.1). Mathlib's compact
spectral theorem gives completeness and finite multiplicity away from zero;
injectivity removes the kernel. The index `ContinuousLinearMap.EigenvectorIndex`
counts each basis vector, not just distinct energies.

At fixed `β > 0`, the [heat trace criterion](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Heat.lean)
is exactly summability of `exp(−β(a + 1/r))`; their sum is the trace.
A Hilbert–Schmidt resolvent suffices at every positive time since each term
is at most `2 exp(−βa) r² / β²`. Compactness alone does not suffice:
`Eₙ = log(n+1)` for `n ≥ 1` gives a divergent sum at `β = 1`.

A supplied bounded operator `Kβ` acting on a Hilbert basis by `exp(−β Eᵢ)`
for real `β,Eᵢ` is trace class exactly when the Boltzmann weights are summable
(`ContinuousLinearMap.isTraceClass_iff_summable_diagonal_weights`).
[`DensityOperator.normalizePositive`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Basic.lean)
normalizes any nonzero positive trace-class operator. Under summability,
[`heatTrace_eq_eigenbasisPartitionFunction_of_basis_action`](../../LeanCondensedMatter/QuantumTheory/Gibbs/HeatOperator.lean)
gives `Tr Kβ = Z = ∑ᵢ exp(−β Eᵢ)`; on a nonempty basis
`inv_partition_smul_heat_eq_eigenbasisGibbsDensityOperator_op` identifies
`Kβ/Z` with the [pure-point Gibbs density](quantum-theory-foundations.md#pure-point-gibbs-distributions).

For an `ℕ`-indexed basis, [`isTraceClass_heat_of_eventually_log_le`](../../LeanCondensedMatter/QuantumTheory/Gibbs/HeatOperator.lean)
applies the [p-series criterion](../../LeanCondensedMatter/QuantumTheory/Gibbs/Boltzmann.lean)
if `β Eₙ ≥ p log n` eventually for some `p > 1`. This fixes one temperature;
[Winter's Gibbs hypothesis](https://arxiv.org/pdf/1507.07775#page=7) requires
a finite partition sum for every `β > 0`.

With compact resolvent, this all-temperature condition is equivalent to
subexponential growth of the eigenvalue count with multiplicities.
More generally, `LinearPMap.forall_isTraceClass_heatOperator_iff_card_le`
characterizes trace-class heat for every `β > b ≥ 0`: for each `α > b`, some
constant `Cα` bounds every finite selection of levels below or at `R` by
`Cα exp(αR)` in cardinality. No ordering of the basis or model-specific
Weyl law is assumed. The forward bound takes `Cα = Z(α)`; conversely, for
`b < α < β` the sums over unit energy intervals have a geometric majorant
with ratio `exp(α − β)`. This does not decide convergence at `β = b`.
The [scalar proof](../../LeanCondensedMatter/Math/Analysis/InfiniteSum/Exponential.lean)
uses Mathlib’s finite fiber sums and geometric series; its ordinary
L-series API fixes natural indices and does not supply this arbitrary-family criterion.

For the sharp occupied-energy multiplier in a gap
([#2552](https://github.com/naoki-cpp/LeanCondensedMatter/issues/2552)),
[`LinearPMap.gapProjection`](../../LeanCondensedMatter/Math/OperatorTheory/Unbounded/LowerResolventCalculus.lean)
uses the signed bounded coordinate `s = −1/(E−a)`. If `a < μ` and
`−1/(μ−a)` is outside its spectrum, the multiplier `1[s < −1/(μ−a)]`
is continuous on that spectrum and vanishes at zero. It defines an
orthogonal projection, independent of the admissible anchor, that selects
precisely the domain eigenvectors below `μ` without a pure-point assumption.
Its **entire range**, not just its eigenvectors, belongs to the Hamiltonian
domain: if `P` is the occupied projection, `(H−a)P` acts on all vectors by a
bounded operator of norm at most `μ−a`. On `D(H)` one has `HPx = PHx`.
The right strong derivative of heat evolution on projected inputs is therefore
represented on the whole Hilbert space by a bounded operator. These statements
do not place the unoccupied subspace inside `D(H)`. At positive time the discarded
heat satisfies `‖exp(−γH)(I−P)‖ ≤ exp(−γμ)`. If heat is already trace class at
`β > 0`, the [trace-ideal estimate](../../LeanCondensedMatter/Math/OperatorAlgebra/TraceClass/Heat.lean)
bounds the trace norm of the discarded part at `β+γ` by
`exp(−γμ) ‖exp(−βH)‖₁`; it does not infer trace class from the gap.
For a bounded observable `W`, `LinearPMap.norm_heatObservable_div_sub_occupied_le`
converts this into a bound on the discarded contribution to
`Tr(exp(−(β+γ)H) W) / Z`: multiply the trace-norm bound by `‖W‖ / ‖Z‖`.
Both traces use the same normalization `Z` (for example, the full partition
function), not the partition function of the truncated state.
In the finite-band [Bloch transport API](../../LeanCondensedMatter/Transport/Topology.lean),
the supplied smooth occupied projector agrees pointwise with the sharp CFC
of the Bloch Hamiltonian. This identification does not construct a smooth
family from pointwise gaps alone.

**Open work.**

- **A jump on the spectrum.** Neither the heat construction nor the gapped
  projection supplies a bounded Borel calculus for an arbitrary discontinuous
  multiplier. See [Teschl, §3.1, Thms. 3.1 and 3.7](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=102)
  for the projection-valued-measure route.
- **Variational principle.** At `β > 0`, specify finite energy via the quadratic
  form of `H − m I`. Prove the free-energy bound for noncommuting density
  operators and characterize equality when the Gibbs state is admissible.
  `EigenbasisGibbsEnergyIntegrable` controls only the Gibbs weights.
