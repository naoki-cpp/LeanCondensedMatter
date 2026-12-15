# Completed-space and infinite-mode boundary

Completion, unbounded-operator domains, thermal summability, and thermodynamic limits are separate
analytic problems. This note records the current completed fermionic and free-bosonic thermal
boundaries and what remains open.

## Completed fermionic representation

```lean
SecondQuantization.Fermionic.CompletedFockSpace Mode
  := ℓ²(Fermionic.Occupation Mode, ℂ)
```

`SecondQuantization.Fermionic.CompletedSpace` owns:

- the canonical occupation Hilbert basis and dense algebraic core;
- bounded completed number, creation, and annihilation operators;
- agreement with the algebraic operators on the finite-support core;
- completed CAR identities;
- maximal diagonal `LinearPMap` operators for unbounded one-particle weights;
- dense-domain, closedness, adjoint, and self-adjointness results for real diagonal weights;
- explicit product domains and free-Hamiltonian/ladder relations;
- finite-dimensional compatibility and finite-mode coordinate truncations.

Uniformly bounded coordinatewise scalar multiplication uses Mathlib `lp.mapCLM`, specialized locally
to completed-space diagonal operators.

`Fermionic.CompletedSpace.SmearedField` extends finite linear combinations of the existing
mode creation operators to all square-summable one-particle mode coefficients. The CAR bound
`‖c†(v)‖ ≤ ‖v‖₂` supplies the hypothesis for Mathlib's `LinearMap.extendOfNorm`; the algebraic
inclusion has dense range. Mode-basis coefficients recover the existing creation operators.
`star_completedCreate` identifies the completed mode operators as Hilbert adjoints using the
same conjugate-transpose coefficient theorem as the finite realization. Annihilation of a
general coefficient vector is the adjoint of its bounded creation field. The creation fields
anticommute, and their mixed CAR is the one-particle inner product times the identity. The adjoint
field annihilates the vacuum; creation on the vacuum preserves the one-particle inner product.

`Fermionic.CompletedSpace.UnitaryLift` realizes the exterior algebra of the full one-particle
ℓ² space by creation fields acting on the vacuum. This realization has dense range, and exterior
transport by a one-particle isometry preserves its inner product. `completedFockUnitary` uses
Mathlib's `LinearEquiv.extendOfIsometry` to lift an arbitrary one-particle unitary on ℓ² modes.
It fixes the vacuum, intertwines the creation fields, and respects identity and composition.
`completedFockUnitary_joint_continuous` lifts strong continuity of a one-particle unitary family
to joint continuity of its Fock action. On the dense exterior realization this follows by creation
and addition; Mathlib's dense-continuity theorem extends it to all vectors using the common
Lipschitz constant one. No operator-norm continuity is assumed.
`completedFockUnitaryGroup` lifts any unitary representation of a group, preserving the order
of multiplication even for noncommuting elements. This uses the multiplicative lift
`Γ(UV) = Γ(U)Γ(V)`, not the additive generator `dΓ`; see [Dereziński, Theorem 13(1)
and §5.5](https://arxiv.org/pdf/math-ph/0511030#page=19).
`completedFockUnitaryGroup_apply_continuous` transfers continuity of each orbit. For
`G = Multiplicative ℝ` it supplies the orbit-continuity hypothesis of
`QuantumTheory.LinearResponse.continuous_commutatorSusceptibility_of_diagonal_density` directly;
the density, its diagonal realization, and bounded observables remain explicit inputs to that
general theorem. For an unbounded self-adjoint one-particle generator, the existing
`LinearPMap.stoneEvolutionUnitaryGroup` and `stoneEvolution_apply_continuous` provide the inputs.
`Fermionic.CompletedSpace.Generator` identifies the zero-time derivative on finite exterior
expressions from an explicitly invariant one-particle subspace. More generally, a realization
`j : V →ₗ[ℂ] ℓ²(Mode)` with one-particle derivative `-i j(T v)` gives the realized Fock derivative
`-i dΓ(T)` using the existing algebraic second quantization. The Stone specialization assumes
`D ⊆ A.domain` and that `A` restricts to `T : D →ₗ[ℂ] D`. Invariance is an explicit condition:
`A.domain` itself need not be invariant under `A`. This is an infinitesimal-action formula;
it does not prove that the chosen subspace is an operator core, identify a maximal Fock domain,
or identify the closure with a self-adjoint second-quantized generator.

`completedFockHamiltonianOn` restricts the lifted unitary group's strong generator to
the realized image of `AlgebraicFock D`. The same domain inclusion gives the derivative
`-i Hψ` at zero and symmetry (`completedFockHamiltonianOn_isFormalAdjoint`), even when
`D` is not dense. Uniqueness of the derivative identifies the action on each realized
expression with `dΓ(T)`, independently of its representative. Compare [Dereziński,
§5.2, Eq. (35) and §5.5](https://arxiv.org/pdf/math-ph/0511030#page=19) with `h = -t A`;
the restriction is not an identification of the full generator domain.
`completedExterior_map_denseRange` gives `completedFockHamiltonianOn_dense_domain`
when the one-particle subspace is dense. Under that extra hypothesis, density and
symmetry allow Mathlib's `LinearPMap.IsFormalAdjoint.le_adjoint` and `adjoint_isClosed` to supply
a closed adjoint extension. Identification of the closure as self-adjoint, maximal-domain
identification and the operator-core property remain separate obligations.

In the pinned Mathlib revision, `Analysis.InnerProductSpace.ExteriorPower`
provides a Hilbert structure only for real, finite-dimensional exterior powers; it cannot directly
supply the complex infinite-dimensional construction needed here. A Hilbert basis in an infinite
one-particle space must not be substituted for a finite-support algebraic basis.
For a diagonal algebraic Fock operator, a continuous extension to the completed space exists
**if and only if its complex diagonal weights are uniformly bounded**. The general theorem
`exists_bounded_diagonal_extension_iff` needs no `Finite` or `Fintype` hypothesis;
`completedBoundedDiagonalOperator_comp_algebraicToCompleted` identifies the extension on
the dense algebraic core. This criterion does not extend arbitrary algebraic endomorphisms
without an operator-norm bound. Genuinely unbounded diagonal weights, such as particle-number
and free-Hamiltonian energies, keep explicit `LinearPMap` domains; completion alone never
licenses coercing an unbounded Hamiltonian or number operator to a
bounded map.

## Thermal boundary

Completed thermal specializations live under `SecondQuantization.Fermionic.Thermal.Completed`.
The full-Fock grand-canonical state uses `Common.grandCanonicalGibbsDensityOperator` with explicit
chemical potential `μ`, whose normalization reuses `QuantumTheory.Gibbs.Eigenbasis`.

The completed free-fermion route includes:

- grand-canonical pure-point Gibbs states with explicit `μ` and occupation-weight summability;
- occupation-basis formulas for bounded expectations and an explicit integrability domain for the
  completed total-number expectation;
- generic unbounded energy expectation through `QuantumTheory.Gibbs.Boltzmann`;
- a one-particle sufficient condition for free-fermion Gibbs summability and the corresponding
  partition-product identity;
- bounded thermal ladder packaging, Gibbs intertwining and KMS rotation with factors
  `exp(±β(εᵢ - μ))`, CAR peel, and the completed Bloch--de Dominicis recursion;
- finite mode-supported sums of bounded creation-annihilation bilinears with their
  Fermi-weighted diagonal Gibbs means, owned by `Fermionic.Thermal.OneBodyExpectation`;
- finite-mode Gibbs truncations at explicit `μ` and dual-norm convergence of expectation
  functionals to the completed grand-canonical Gibbs expectation.

This convergence is uniform over the operator unit ball on one fixed Fock space. It is not a
thermodynamic limit or a general trace-norm convergence theorem. For finite fermionic mode sets, the completed grand-canonical density
is intertwined with the finite Gibbs density under `Common.completedFiniteHilbertEquiv`;
the finite density expectation is the `Finsupp.summableDiagonalTraceRatioLinear`.
This finite bridge does not extend to a trace-ratio identification for arbitrary completed operators.

The finite second-quantization expectation in `Thermal.OneBodyExpectation` consumes the same
completed finite-sum theorem through the existing algebraic-core expectation bridge. The full mode
type need not be finite for the completed theorem: only the observable's specified mode support
is finite. This is not yet the general finite-rank formula, because a finite-rank one-particle
operator can have vectors with infinite support in the chosen mode basis. Arbitrary one-body
observables and unbounded `dΓ(A)` still require their own realization and integrability conditions.

## Completed bosonic free thermal representation

`SecondQuantization.Bosonic.CompletedFockSpace Mode := ℓ²(Bosonic.Occupation Mode, ℂ)` specializes
the same Common completed occupation-space infrastructure. For **`β > 0`** and
nonnegative one-particle energies, the free heat operator `exp (-βH₀)` is
bounded with norm exactly one: the vacuum attains the bound, even if there are no modes.
The common Hilbert-basis diagonal trace-class criterion gives
`completedFreeHeatOperator_isTraceClass_iff`: trace class is **equivalent** to
`EigenbasisGibbsSummable (freeEigenvalue ε) β`. The latter condition supplies:

- equality of its trace with the explicit grand-canonical partition function at `μ = 0`;
- normalization to `Common.grandCanonicalGibbsDensityOperator ε β 0`. General `μ`
  is supplied directly by the Common API, not a bosonic zero-μ constructor.

For arbitrary `Mode`, `eigenbasisGibbsSummable_freeEigenvalue_iff` characterizes
occupation summability by **both** `0 < β * ε i` for every mode and one-particle
`EigenbasisGibbsSummable ε β`. Restriction to each occupation ray and to the one-particle
sector gives necessity. For sufficiency, `Finsupp.graph` and Mathlib's summability of
finite-subset products require no countability typeclass. This is the diagonal case
of [Dereziński, §11 (95)–(96) and §11.1](https://arxiv.org/pdf/math-ph/0511030#page=53);
it does not prove the infinite partition-product identity.

The grand-canonical criterion `eigenbasisGibbsSummable_grandCanonicalEnergy_iff`
uses `ε i - μ`. For finite `Mode` and `β > 0`, the one-particle sum is automatic:
the free and grand-canonical conditions reduce respectively to `∀ i, 0 < ε i`
and `∀ i, μ < ε i`. An empty mode set contributes only the vacuum.

This does not make bosonic creation, annihilation, number, or interacting Hamiltonians bounded.
The single-mode number operator and free Hamiltonian are now represented separately as maximal
diagonal `LinearPMap` operators on their natural weighted `ℓ²` domains. Their finite-support
algebraic core agrees with the existing algebraic operators, and the real diagonal weights make both
operators self-adjoint through the Common diagonal analytic theory. Creation and annihilation are
represented as maximal weighted-shift `LinearPMap` operators on the natural square-root occupation
domains, are densely defined and closed, and are mutual adjoints. They agree with the algebraic
ladder operators on the finite-support core. For each mode, both mixed products have maximal domain
`Dom(Nᵢ)` and satisfy `aᵢ† aᵢ = Nᵢ`, `aᵢ aᵢ† = Nᵢ + 1`, and the equal-mode completed CCR there.
An ordered number-conserving quartic vertex is also defined as the exact domain-aware composition
`a† a† a a` of four completed ladder `LinearPMap` operators. A finite family of such vertices now
has the canonical common intersection domain, which contains the algebraic finite-support core and
is therefore dense. The corresponding finite completed quartic interaction is a `LinearPMap` sum on
that domain and agrees there on the algebraic core with `Common.fieldInteractionOn` specialized to quartic legs. These exact
domains have not yet been replaced by closed-form weighted `ℓ²` descriptions.

## Finite-mode fermionic compatibility

For finite fermionic `Mode`, the completed occupation space is finite dimensional and is canonically related to
the finite Hilbert Fock realization through `SecondQuantization.Common.CompletedSpace` compatibility
results. The same generic pure-point Gibbs probabilities are used on both representations; no
independent finite Gibbs state model is required.

For arbitrary `Mode`, finite-mode projections indexed by `Finset Mode` are contractions, eventually
fix algebraic vectors, and converge strongly to the identity. No countability assumption on `Mode` is
needed for that representation-level statement.

## Stationary completed Gibbs states

`Common.Thermal.CompletedResponse` connects the existing summable grand-canonical density
to the unitary-group linear-response interface: it is stationary under Stone evolution of any
real diagonal energy function on the same occupation basis. The statement applies to both
statistics without a finite-mode hypothesis. Physical Hamiltonian energies divided by ℏ may be
used independently of the thermal generator `E - μ N`. The observable remains bounded; this
does not supply response theory for unbounded currents or an infinite-volume equilibrium state.

The analysis input is `LinearPMap.stoneEvolution_eigenvector`: a domain eigenvector of real
energy `E` evolves by the phase `exp(-i t E)`. It follows from the existing strong Stone derivative,
Mathlib's exponential derivative, and derivative-zero constancy using an integrating factor.
Eigenvector expectation invariance now follows from cancellation of this phase with its conjugate.
For completed diagonal generators, `completedDiagonalOperator_basisState` supplies the eigenvector
hypothesis directly. This identifies occupation-basis time evolution without a finite-mode assumption. It uses diagonal
Stone dynamics; the general fermionic unitary lift described above is a separate construction.
Stationarity of a Gibbs density under mode-mixing dynamics would require its own invariance hypothesis.

`Common.Thermal.CompletedResponse` supplies positive-switching-rate integrability of the existing
adiabatic scalar kernel for this completed Gibbs density under real diagonal Stone dynamics.
`IsTraceClass.continuous_trace_comp_right_of_diagonal` uses continuous diagonal matrix coefficients
and a uniform operator bound, with the density weights providing a summable majorant through
Mathlib's `continuous_tsum`. `Response.DensitySusceptibility` applies that fact to the scalar
commutator using strong continuity of the unitary group. It does not require operator-norm
continuity of observable orbits, and does not extend this conclusion to arbitrary normalized
functionals. The causal extension is measurable and the existing exponential-damping theorem
then gives integrability for every positive switching rate. The zero-rate limit remains separate.

## Open work

- identify the arbitrary-mode free-boson partition sum with the convergent infinite product
  of one-mode geometric partition functions;

- explicit weighted-domain characterizations and identities for mixed-mode and quartic bosonic
  ladder products;
- completed interacting-Hamiltonian domain/control beyond the finite quartic interaction itself;
- interacting completed-space Dyson theory with all required product domains;
- stronger convergence topologies for Gibbs truncations when justified;
- infinite-volume or thermodynamic limits with an explicit directed system, observable algebra,
  state topology, and uniform estimates.
