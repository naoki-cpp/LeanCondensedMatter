# Unifying mathematical structures: candidate roadmap

Proposals (`idea`), not adopted interfaces. See [ADR 0021](../adr/0021-intrinsic-mathematical-structures.md).

## Candidates and current boundaries

Start with exchange signs, then multisource correlations and source-derived
response. Extend other interfaces only for a concrete consumer.

## 1. Z₂-graded operator algebra

For the exchange sign use fermion parity: boson creation changes total
particle number but is even.
For homogeneous degrees `a,b` test `AB − (−1)^(ab) BA`, with products of
degree `a+b` modulo two. Mixed sums need not be homogeneous.

[`ExchangeAlgebra`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/ExchangeAlgebra.lean)
specializes `ScalarExchange.qCommutator` by [`Statistics.zetaInt`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/Statistics.lean).
The [pairing signs](../../LeanCondensedMatter/SecondQuantization/Common/Thermal/BlochDeDominicis/PairingWeight.lean)
already use `pow_eq_pow_of_modEq`. Test Mathlib's graded algebra API on an
existing exchange identity and a mixed even/odd identity, preserving Fock domains.

## 2. Multisource generating functional

For `Z(0) = 1` over a commutative ℚ-algebra, the [one-variable bridge](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
gives classical cumulants `n! [Xⁿ] log Z`. Identifying them with
[connected contributions](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/ConnectedDecomposition.lean)
requires a multiplicative decomposition with moment `n! [Xⁿ] Z` for **every**
label set of size `n`. Unequal singleton moments already violate this condition.

Beyond the [finite-set API](linked-cluster-theorem.md), normalize an insertion
series by its invertible zero-source term. Extract higher ordered and connected
correlators from `Z[J]` and `log Z[J]` with explicit factorials. Use commuting
sources for even observables; fix Grassmann derivative order for odd fields.
Convergence and analytic differentiation require separate arguments.

## 3. Parameter-dependent operator-valued Green functions

At a fixed parameter [`IsSelfEnergy`](../../LeanCondensedMatter/Transport/Resolvent/SelfEnergy.lean)
requires both `G = G₀ + G₀ Σ G` and `G = G₀ + G Σ G₀`.
With two-sided inverses this is equivalent to `Σ = G₀⁻¹ − G⁻¹`.

For [resolvents](../../LeanCondensedMatter/Transport/Resolvent/Basic.lean) and
[finite SCBA](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean), identify
a common domain for `G(z)` and `Σ(z)` and prove a shared analyticity or
adjoint-reflection result. Keep exact averaging separate from Born and SCBA
approximations. Boundary values on the real axis need a limiting argument.

## 4. Ordered-simplex shuffle extensions

[`FamilySlotShuffleTo.sum_integral_eq_mul_prod`](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean)
sums shuffled integrals to a common constant times the product of local integrals.
[R054](combinatorics.md#ordered-simplex-shuffle-identities) assumes a finite family,
factorization and measurable, locally bounded complex integrands. Noncommuting
products need a separate theorem specifying factor order.

## 5. Source-dependent Hamiltonian and response derivatives

In the [parabolic model](../../LeanCondensedMatter/Models/Parabolic2DEG/Response.lean),
`hasDerivAt_hamiltonianOperator_vectorPotential` identifies the derivative at
zero field with minus the current. The [response channel](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/SourceCoupling.lean)
takes the measured observable's derivative separately.

If `J = −H′`, the current variation `J′(0) = −H″(0)` needs a second derivative:
for nonzero bounded self-adjoint `A`, `H(λ) = λ|λ| A` is differentiable but
`J(λ) = −2|λ| A` is not differentiable at zero. Specify signs, domains and source profiles.
Gauge invariance, continuity equations and proper spin-current interpretations
need separate arguments.

## 6. Projector-based non-Abelian Berry geometry

For smooth strictly periodic orthogonal projectors in finite dimension,
[`PeriodicBlochProjector.berryCurvature`](../../LeanCondensedMatter/Transport/Topology.lean)
is the real, periodic, antisymmetric scalar `i Tr(P [∂ᵤP, ∂ᵥP])`. The
[rank-one comparison](../../LeanCondensedMatter/Math/Geometry/Berry/Pointwise.lean)
uses local identities, not a global eigenvector frame.

Using `IsStarProjection`, construct parallel transport on the range and
recover the scalar as `i` times the trace of the projected connection's
curvature `P [∂ᵤP, ∂ᵥP] P`. Smoothness from a gap, Brillouin-zone integration
and Chern integrality are separate tasks.

## 7. Contour-ordered correlation functions

Find a restriction theorem shared by [imaginary-time ordering](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/TimeOrdering.lean)
and a real-time retarded or Keldysh calculation. Supply contour orientation,
equal-time ordering, statistics signs and operator domains. Impose KMS
boundary conditions for appropriate equilibrium states, not for arbitrary
nonequilibrium contours.

## 8. Projective representations of symmetries

For projective lifts `U(g) U(h) = ω(g,h) U(gh)` on a nonzero space,
associativity gives `ω(g,h) ω(gh,k) = (g·ω(h,k)) ω(g,hk)`: unitary
elements fix phases and antiunitary ones conjugate them. Test magnetic
translations with nontrivial flux against Mathlib's cohomology API. Spin one-half is linear
for `SU(2)` and projective for `SO(3)`.

## Selection and review criteria

Identify the canonical owner and two consumers. State the shared theorem with
its sign, normalization, domain and regularity assumptions. Compile a small
pilot showing what duplication it removes before expanding the API. Prefer a
theorem or explicit structure unless instance inference is canonical.
