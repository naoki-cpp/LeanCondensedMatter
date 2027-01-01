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

The [one-variable formula](combinatorics.md#formal-log-bridge) assigns the same
moment to all singletons. For [distinct sources](linked-cluster-theorem.md#formal-source-targets),
divide by the invertible zero-source term before taking the logarithm.
Use commuting sources for even observables and fix Grassmann derivative
order for odd fields. Specify factorials for repeated commuting sources;
analytic differentiation requires a separate convergence argument.

## 3. Parameter-dependent operator-valued Green functions

At a fixed parameter [`IsSelfEnergy`](../../LeanCondensedMatter/QuantumTheory/GreenFunction/SelfEnergy.lean)
requires both `G = G₀ + G₀ Σ G` and `G = G₀ + G Σ G₀`.
With two-sided inverses this is equivalent to `Σ = G₀⁻¹ − G⁻¹`.

Adjunction exchanges the two equations. [Finite averages](../../LeanCondensedMatter/QuantumTheory/Disorder/Resolvent.lean)
already respect regulator reversal, and [self-consistent Born theory](../../LeanCondensedMatter/Transport/Disorder/SCBA.lean)
constructs the advanced side by adjunction. The target is a family on an
explicit complex domain: prove analytic dependence of `G(z)` and `Σ(z)`
there, keeping exact averages distinct from the approximation. Real-axis
boundary values need a limiting argument.

## 4. Ordered-simplex shuffle extensions

To extend the [scalar shuffle identity](combinatorics.md#ordered-simplex-shuffle-identities),
distinguish the order of integration from the order of multiplication.
For one constant factor `A` and one `B` integrated on `[0,1]`, the product
is `AB`. Ordering factors by time would give `(AB + BA)/2`. Preserve the
original factor order or supply a commutation hypothesis.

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
