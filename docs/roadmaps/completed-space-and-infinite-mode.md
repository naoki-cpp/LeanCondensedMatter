# Completed-space and infinite-mode boundary

For either statistics the completed occupation space is `ℓ²(Occupation Mode, ℂ)`.
The algebraic finite-support vectors are dense. Density does not make an unbounded
operator continuous, make Gibbs weights summable, or define a thermodynamic limit.

## Completed fermionic representation

For linearly ordered modes, `Fermionic.CompletedSpace.SmearedField` extends creation
from finitely supported coefficients to all one-particle ℓ² vectors. The CAR bound
gives continuity; the vacuum attains the bound (`norm_completedCreateField`).
The adjoint field annihilates the vacuum, and the mixed anticommutator is the
one-particle inner product times the identity. Mode fields recover the algebraic
operators on finite support. The **single-mode** number operator is the bounded
projection `cᵢ† cᵢ`. This does not bound the **total** particle number on infinite modes.

The shared `Common.exists_bounded_diagonal_extension_iff` characterizes bounded
extension by uniform boundedness of the **configuration** weights, not just the
one-particle weights. For general weights `Common.completedDiagonalOperator` acts on the
maximal domain `{ψ ∈ ℓ² : w ψ ∈ ℓ²}` (pointwise multiplication). It is closed and densely
defined, and self-adjoint for real weights.

For this diagonal operator `D`, let `A` be a bounded [weighted composition operator](../../LeanCondensedMatter/SecondQuantization/Common/CompletedSpace/Diagonal.lean):
`(Aψ)ₙ = aₙ ψ(σ(n))` on a mask and zero elsewhere. If `w(n) = w(σ(n)) + c` on the mask,
then for `ψ ∈ Dom(D)` the sequence `(w(n) (Aψ)ₙ)ₙ` equals `A D ψ + c A ψ ∈ ℓ²`.
Thus `A` preserves `Dom(D)` and `[D,A] = c A` there, without requiring a permutation or
unit-modulus coefficients.
For [fermionic creation and annihilation](../../LeanCondensedMatter/SecondQuantization/Fermionic/CompletedSpace/ProductDomain.lean)
the shifts are respectively `+εᵢ` and `−εᵢ` on the free Hamiltonian domain.

### Unitary lift and generator

`Fermionic.CompletedSpace.UnitaryLift` realizes the algebraic exterior space of
one-particle ℓ² vectors densely via creation on the vacuum. The pinned Mathlib
[exterior-power inner product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/ExteriorPower.lean)
requires a finite-dimensional real space and cannot supply this realization.

`completedFockUnitary` lifts a unitary **between** one-particle spaces, including
different mode types. It maps vacuum to vacuum, intertwines creation, and preserves
composition. `completedFockUnitary_joint_continuous` requires continuous one-particle
orbits, not operator-norm continuity. `completedFockUnitaryGroup` lifts group
representations with the same multiplication order, and
`completedFockUnitaryGroup_apply_continuous` transfers orbit continuity.
Compare the multiplicative rule `Γ(UV) = Γ(U)Γ(V)` in
[Dereziński, Theorem 13(1) and §5.5](https://arxiv.org/pdf/math-ph/0511030#page=19)
with the **additive** infinitesimal action below.

For a self-adjoint one-particle `A`, take a subspace `D ⊆ Dom(A)` on which
`A` restricts to `T : D → D`. Invariance is an assumption, not a property of every operator
domain. `completedFockHamiltonianOn` restricts the lifted Stone generator to the
realized image of `AlgebraicFock D`. The derivative there is `−i dΓ(T)`;
`completedFockHamiltonianOn_isFormalAdjoint` gives symmetry even for nondense `D`.
If `D` is dense, `completedFockHamiltonianOn_dense_domain` gives a densely defined
restriction. This does **not** identify a maximal domain, prove the operator-core
property or establish self-adjointness of the closure.

### Thermal boundary

Write `ξᵢ = εᵢ − μ` and `wᵢ = exp(−βξᵢ)`. For free fermions on arbitrary mode
sets, `grandCanonicalGibbsSummable_iff_mode` states that full occupation weights
are summable **iff** the one-particle weights are. Under this condition,
`grandCanonicalPartitionFunction_eq_tprod_one_add` gives `Ξ = ∏ᵢ (1 + wᵢ)` and
`grandCanonicalParticleNumberIntegrable_of_gibbsSummable` guarantees a finite first
number moment. The latter uses `N ≤ 2^N` and the summable finite-subset products of `2wᵢ`;
it is not a general property of trace-class densities.

For linearly ordered modes, this summable free state gives the
[CAR/KMS pairing theorem](thermal-expectation-architecture.md#fermionic-implementations).
`grandCanonicalGibbsExpectation_sum_create_comp_annihilate` evaluates a bounded
bilinear supported on a specified finite mode set by its Fermi-weighted diagonal.
Finite **mode support** is stronger than finite rank: even a rank-one operator can
involve infinitely many coordinates. Arbitrary unbounded `dΓ(A)` needs separate
domain and integrability estimates.

### Finite-mode fermionic compatibility

For finite modes, `Common.completedFiniteHilbertEquiv` identifies the completed
and finite occupation Hilbert bases. For operators agreeing on the algebraic
core, `Common.finiteGibbsExpectation_eq_completed_of_algebraicCore` transports
the expectation, not an unrestricted infinite-dimensional trace ratio.

Finite-mode projections converge **strongly** along finite subsets ordered by inclusion.
By `Common.one_sub_completedCoordinateProjection` and `Common.norm_completedCoordinateProjection`,
the error has norm one whenever a mode is omitted (its singleton occupation is discarded)
and zero otherwise. With summable occupation weights,
`tendsto_completedFreeModeTruncatedGibbsDensityOperator_expectation` gives
**dual-norm** convergence of the normalized expectation functionals, uniform
on the operator unit ball of one fixed Fock space. This is not a thermodynamic limit.

## Completed bosonic free thermal representation

Write `ξᵢ = εᵢ − μ`. By `eigenbasisGibbsSummable_grandCanonicalEnergy_iff`,
occupation weights are summable **iff** `βξᵢ > 0` for every mode and the
one-particle weights `exp(−βξᵢ)` are summable.
A zero gap prevents summability along one occupation ray. Infinitely many modes
with the same positive scaled gap already violate one-particle summability. For finite modes
and `β > 0` only `μ < εᵢ` remains, vacuously for no modes. At `μ = 0` see
`eigenbasisGibbsSummable_freeEigenvalue_iff`. This is the diagonal confined-gas
criterion; compare [Dereziński, §11, (95)–(96) and §11.1](https://arxiv.org/pdf/math-ph/0511030#page=53).

For `β > 0` and nonnegative energies, `exp(−βH₀)` has norm one by the vacuum.
It is trace class exactly when the occupation weights are summable
(`completedFreeHeatOperator_isTraceClass_iff`); its trace then equals the
partition function at `μ = 0`. For `H₀ − μN`, grand-canonical summability forces
positive shifted energies and gives
`grandCanonicalAlgebraicPartition_eq_completedFreeHeatOperator_trace`.
Equality of totalized sums alone proves neither convergence nor normalization.

The free Hamiltonian and each `Nᵢ` are self-adjoint on their maximal diagonal
domains. The ladders are closed, densely defined mutual adjoints with the same
square-root occupation domain. Both equal-mode mixed products have domain
`Dom(Nᵢ)`: `aᵢ† aᵢ = Nᵢ` and `aᵢ aᵢ† = Nᵢ + 1` there.

`tendsto_completedParticleNumberTruncation` gives strong convergence of the
particle-number cutoffs. For **nonempty** modes,
`norm_one_sub_completedParticleNumberTruncation` gives `‖1 − P≤N‖ = 1` at
every cutoff, excluding operator-norm convergence.

## Stationary completed Gibbs states

`Common.Thermal.CompletedResponse` treats either statistics. A summable grand-canonical
density is stationary for Stone evolution generated by **any real diagonal** on the
same occupation basis: eigenvector phases cancel. The physical generator can differ
from `H − μN`. A mode-mixing lift needs a separate invariance argument.

For bounded observables, strong continuity suffices for the scalar susceptibility
with a diagonal density. `adiabaticIntegrable_grandCanonicalGibbsDensityOperator`
gives integrability for positive switching rate, not the zero-rate limit or
response to unbounded currents.

## Interacting Fock domains and convergence

A finite sum of bosonic [quartic vertices](../../LeanCondensedMatter/SecondQuantization/Bosonic/CompletedSpace/Quartic.lean)
acts on the dense intersection of their iterated composition domains.
`completedQuarticInteractionOn_algebraicCore` identifies its action on
finite support, not a self-adjoint realization of the Hamiltonian.

**Domain target.** Characterize mixed-mode and quartic product domains
by weighted ℓ² conditions. Specify hypotheses for a self-adjoint interacting
Hamiltonian and justify the domains of its Dyson products.

**Convergence test, not a formalized result.** Stability for positive coupling
does not imply analyticity at zero. At `β = 1`, take a single mode with
number operator `N` and `H(λ) = N + λ(a†)²a²`. The [ladder action](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CreationAnnihilation.lean)
gives `Tr exp(−H(λ)) = ∑ₙ exp(−n − λ n(n−1))` for `λ ≥ 0`. Each formal
coefficient is finite. Yet for `k ≥ 1` the term `n = 2k` alone bounds
the absolute order-`k` coefficient of the unnormalized trace from below by
`exp(−2k) [2k(2k−1)]ᵏ / k!`: all contributions have sign `(−1)ᵏ`.
Since `k! ≤ kᵏ`, the series has radius zero. For other models, seek a
geometric coefficient bound to prove convergence, or estimate fixed-order
remainders instead. Thermodynamic limits also require uniform control as
the volume grows.

## Open work

- Identify the free-boson partition sum with the infinite product of geometric factors.
- Establish [interacting domain and remainder estimates](#interacting-fock-domains-and-convergence).
- Relate truncation convergence to trace norms, and specify the observable algebra,
  state topology, directed system and uniform estimates for a thermodynamic limit.
