# Unifying mathematical structures: candidate roadmap

Status: `idea`. [ADR 0021](../adr/0021-intrinsic-mathematical-structures.md)
sets the design principle. The proposals below are not adopted interfaces.

## Candidates and current boundaries

Start with graded exchange. Multisource correlations and source-derived response
are the next physics targets. Green families and shuffle extensions depend on
specific consumers. Non-Abelian geometry, contour ordering and projective
symmetries are longer-term directions.

## 1. Z₂-graded operator algebra

For homogeneous operators of parities `a,b`, test the bracket
`AB − (−1)^(ab) BA`. The sign selects an anticommutator for two odd factors
and a commutator otherwise.
Specify homogeneous components with products in degree `a+b` modulo two;
a general sum need not have a parity.

[`ExchangeAlgebra`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/ExchangeAlgebra.lean)
specializes `ScalarExchange.qCommutator` using [`Statistics.zetaInt`](../../LeanCondensedMatter/SecondQuantization/Common/Algebra/Statistics.lean).
Check Mathlib's graded algebra API and `pow_eq_pow_of_modEq` against the
[pairing signs](../../LeanCondensedMatter/SecondQuantization/Common/Thermal/BlochDeDominicis/PairingWeight.lean).
Recover an existing exchange identity and a mixed even/odd identity without
changing the Fock representations or suppressing operator domains.

## 2. Multisource generating functional

The [formal-log bridge](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean)
uses a one-variable series with constant coefficient one over a commutative
ℚ-algebra. Its [connected contributions](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/ConnectedDecomposition.lean)
require a connected decomposition, multiplicative weights and matching moments.

Choose a higher-point consumer beyond the [finite-set API](linked-cluster-theorem.md).
Construct unnormalized insertion moments, specify how to normalize `Z[J]`, and
recover ordered and connected correlators from coefficients of `Z[J]` and
`log Z[J]`. Distinguish commuting sources for even observables from Grassmann
sources for odd fields, including derivative order. Formal coefficients alone
do not imply analytic convergence or differentiability.

## 3. Parameter-dependent operator-valued Green functions

At a fixed parameter [`IsSelfEnergy`](../../LeanCondensedMatter/Transport/Resolvent/SelfEnergy.lean)
requires both `G = G₀ + G₀ Σ G` and `G = G₀ + G Σ G₀`.
The inverse-difference formula needs two-sided inverses.

For [resolvents](../../LeanCondensedMatter/Transport/Resolvent/Basic.lean) and
[finite SCBA](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean), identify
a common domain for `G(z)` and `Σ(z)` and prove a shared analyticity or
adjoint-reflection result. Keep exact averaging separate from Born and SCBA
approximations. Boundary values on the real axis need a limiting argument.

## 4. Ordered-simplex shuffle extensions

[`FamilySlotShuffleTo.sum_integral_eq_mul_prod`](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean)
sums shuffled complex scalar integrals to a common constant times the product
of local integrals. It assumes a finite family, factorization and measurable,
locally bounded local integrands. See [R054](combinatorics.md#ordered-simplex-shuffle-identities)
for fixed-size and family-order forms. Weaken these hypotheses only for a concrete
application. Noncommuting products need a separate theorem specifying factor order.

## 5. Source-dependent Hamiltonian and response derivatives

In the [parabolic model](../../LeanCondensedMatter/Models/Parabolic2DEG/Response.lean),
`hasDerivAt_hamiltonianOperator_vectorPotential` identifies the derivative at
zero field with minus the current. The [response channel](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/SourceCoupling.lean)
takes the measured observable's derivative separately.

To derive both from `H(λ)` with `J = −H′`, require a derivative of `J` at zero:
`J′(0) = −H″(0)`. For example, `H(λ) = λ|λ| A` is differentiable, but
`J(λ) = −2|λ| A` is not differentiable at zero for nonzero bounded self-adjoint
`A`. Specify the coupling sign, operator domains and source profile. Gauge invariance, a continuity equation and the
proper spin-current interpretation require independent arguments.

## 6. Projector-based non-Abelian Berry geometry

For a smooth strictly periodic orthogonal projector in finite dimension,
[`PeriodicBlochProjector.berryCurvature`](../../LeanCondensedMatter/Transport/Topology.lean)
is already the real scalar `i Tr(P [∂ᵤP, ∂ᵥP])`. Periodicity and antisymmetry
are proved. The [rank-one comparison](../../LeanCondensedMatter/Math/Geometry/Berry/Pointwise.lean)
uses local projector and derivative identities, not a global eigenvector frame.

The new target is endomorphism-valued curvature and parallel transport on
the range of `P`. For the projected connection, compare `P [∂ᵤP, ∂ᵥP] P`
with the scalar convention by taking `i` times its trace. Reuse `IsStarProjection`.
Deriving a smooth projector from a gap, integrating over a Brillouin zone and
proving Chern integrality are separate tasks.

## 7. Contour-ordered correlation functions

Find a restriction theorem shared by [imaginary-time ordering](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/TimeOrdering.lean)
and a real-time retarded or Keldysh calculation. Supply contour orientation,
equal-time ordering, statistics signs and operator domains. Impose KMS
boundary conditions for appropriate equilibrium states, not for arbitrary
nonequilibrium contours.

## 8. Projective representations of symmetries

For unitary representatives, `U(g) U(h) = ω(g,h) U(gh)` has a phase-valued
2-cocycle. With antiunitary elements the action on phases includes conjugation.
Test a nontrivial cocycle, for example magnetic translations, against Mathlib's
representation and group-cohomology APIs. Spin one-half is linear for `SU(2)`
and projective for `SO(3)`.

## Selection and review criteria

Identify the canonical owner and two consumers. State the shared theorem with
its sign, normalization, domain and regularity assumptions. Compile a small
pilot showing what duplication it removes before expanding the API. Prefer a
theorem or explicit structure unless instance inference is canonical.
