# Quantum theory foundations (Track A)

See [the project roadmap](../roadmap.md) for cross-track status and
[the density-state architecture](../architecture/quantum-density-theory.md) for ownership.

## Minimal bounded theory

Status: `proved`.

`QuantumTheory/Postulates.lean` defines the density-operator state model, bounded self-adjoint
observables, Born event probabilities by the trace rule, and state conjugation by an arbitrary
unitary. Construction and normalization of the Born measure, bounded Hamiltonian propagation,
and picture equivalence live in downstream feature modules.
Normalized vectors are points
of Mathlib's unit sphere, used only as computational representatives of rank-one density states.

## Bounded one-particle dynamics

Status: `proved` and dimension-independent.

For a bounded self-adjoint `H₀` and `ℏ > 0`, the linear-response dynamics layer provides

```text
U₀(t) = exp (-(i t / ℏ) H₀),
```

with unitarity, norm preservation, Schrödinger-picture state evolution, Heisenberg observable
evolution, density-operator evolution, density-state expectation equivalence between pictures,
and preservation of the pure-density predicate.

`QuantumTheory/LinearResponse/Dynamics/Unitary` specializes Mathlib's `Unitary.conjStarAlgAut`
to a one-parameter unitary group `U : Multiplicative ℝ →* unitary (H →L[ℂ] H)`.
`heisenbergEvolution U t` is the star-algebra automorphism `A ↦ U(t)† A U(t)`.
Composition, relative-time commutators, norm preservation, and `IsStationary` do not assume a
bounded generator or operator-norm continuity. The group uses Mathlib's monoid homomorphism and
unitary subtype, without an additional dynamics structure.

`freePropagatorGroup system` supplies this group for a bounded physical Hamiltonian.
`LinearPMap.stoneEvolutionUnitaryGroup` supplies the same group type for an unbounded self-adjoint
generator through the existing Stone evolution. The Stone generator includes the desired time
scale; it is not automatically a physical Hamiltonian with an implicit factor of `ℏ⁻¹`.
The bounded representation's application formula remains explicit for operator-coordinate and
differential calculations.
The Stone API identifies the self-adjoint generator domain exactly with strong differentiability
of its orbit at zero (`mem_domain_iff_stoneEvolution_differentiableAt_zero`) and proves generator
uniqueness (`eq_of_stoneEvolution_eq`). The abstract Hilbert-space structure alone does not
select a position, momentum, particle number or charge. These are supplied by the configuration
and symmetry data of a physical representation. Coordinate multiplication and occupation weights
remain the definitions of their observables; the generic diagonal Stone phase and the general
Stone derivative describe the associated transformations without redefining those observables.

`Response/RetardedSusceptibility` and `Response/Channel` take the propagator group and an explicit
real `hbar` rather than a bounded system. Their bounded observables, causal support, stationarity
reduction, and uniform commutator bounds do not require a bounded generator. The scalar kernel's
continuity theorem takes norm continuity of the measured observable's orbit as an explicit
hypothesis. Existing bounded-system frequency consumers discharge it with
`continuous_heisenbergEvolution`; strong continuity of Stone propagators alone is not used to
infer it. Physical callers supply positive `hbar` and consistently scaled propagators.

The frequency, fixed-rate adiabatic, and finite/infinite observation-time constructions take the
same unitary-group input with explicit `hbar`. Uniform bounds need no continuity hypothesis.
Positive-rate integrability requires measurability of the scalar causal kernel, while convergence
of observation windows takes integrability directly. Finite-volume fermionic conductivity and
bounded eigenbasis consumers prove the measurable-kernel hypothesis from their existing
norm-continuous observable orbits. No general inference from strong continuity alone is made.

`Perturbation/TimeDependent` and the Kubo derivation also take the same unitary group, with bounded
operator-valued perturbations and explicit interaction-picture norm bounds and interval
integrability. The coupling derivative at zero, density first variation, scalar-source Kubo
formula, and affine observable/contact response use the shared Dyson construction. Continuous,
uniformly bounded Hermitian interaction-picture perturbations give unitary Dyson propagators and
the existing normalized-expectation pullback. None of these statements requires an operator-norm
time derivative of the unperturbed group. Scalar majorant estimates use `|hbar|`; physical models
supply `hbar > 0`, recovering the usual positive-ℏ expressions.

The causal convolution remains a totalized integral until the relevant integrability conditions
are supplied. The Kubo theorem identifies the derivative of the defined interaction-picture Dyson
expectation with the response integral. For an unbounded physical Hamiltonian, identifying the full
Schrödinger-picture propagator with the evolution generated by `H₀ + λ V(t)` still requires domain
and evolution arguments. A Stone or completed-Fock application must supply its state, admissible
bounded perturbations, and any scalar measurability needed for frequency response. Unbounded
perturbations and currents are not covered by this bounded-operator Dyson theory.

The equations-of-motion layer proves bounded Schrödinger, Heisenberg, and von Neumann equations in
operator/norm differentiable form. Conservation results show that observables commuting with `H₀`
have stationary expectations and density operators commuting with `H₀` are fixed by the free
evolution.

Reusable bounded adjoint conjugation lives in
`Math/OperatorAlgebra/Conjugation/AdjointConjugation.lean`; general eigenspace transport under a linear equivalence lives in `Math/LinearAlgebra/Eigenspace/Conjugation.lean`. General trace-class
closure and trace invariance under adjoint conjugation live in
`Math/OperatorAlgebra/TraceClass/Ops.lean`. The physics layer consumes these
analysis-owned APIs.

The reusable Hilbert-basis diagonal operator construction lives under
`Math/OperatorTheory/Diagonal.lean`; density and Gibbs constructors consume that neutral API through
the TraceClass adapters where positivity and spectral trace data are required.

## Density operators, physical pure states, expectations, and purity

Status: `proved` for the current positive general trace-class density model and density-backed
physical pure states.

`QuantumTheory.DensityOperator H` bundles a positive bounded operator with general trace-class
membership and canonical complex trace `1`; compact self-adjoint spectral data are derived. `QuantumTheory.IsPureDensity ρ` expresses existence of a normalized representative through
`QuantumTheory.pure`. The API includes:

- the phase-invariant map `QuantumTheory.pure` from unit vectors to rank-one projectors;
- equivalence between equality of normalized rank-one density operators and unit-modulus global-phase
  equivalence of their representatives;
- density-state expectations with exact diagonal formulas for rank-one states;
- preservation of the pure-density predicate under density evolution and exact agreement with
  representative evolution;
- normalized complex and lossless real observable expectations;
- positivity, reality, contractivity, and summability-controlled Hilbert-basis formulas
  without a countability hypothesis on the basis index;
- finite-dimensional matrix-trace specializations;
- trace purity `Tr(ρ²)` with spectral representation, `0 ≤ purity ρ ≤ 1`, `purity (pure ψ) = 1`, and the dimension-independent
  characterization `IsPureDensity ρ ↔ purity ρ = 1`;
- the ordinary matrix trace as a finite-dimensional specialization.

The maximal-purity converse uses the existing compact self-adjoint spectral reconstruction and does
not require an additional finite-dimensional assumption. An explicit one-dimensional-range predicate
is not needed for this characterization and should be added only if it has independent downstream
use. A projective/ray presentation remains optional rather than the storage type.

## Discrete POVMs and Born probabilities

Status: general measurable POVM/PVM framework with countable strongly normalized effect-family constructors.

`POVM H M` uses scalar diagonal measures to express countable additivity. Each measurable event
has a canonical nonnegative `NNReal` Born probability. For countable outcomes with measurable
singletons, the singleton probabilities are summable with total probability `1` and are packaged
as `bornPMF P ρ : PMF M`. The real-valued view is derived from the same probability rather
than by taking an arbitrary complex real part.

For finite outcomes, `POVM.measurementExpectation` defines the Born-weighted mean of a real
measurement value. `POVM.firstMoment` is its self-adjoint operator, with trace and pure-state
matrix-element representation theorems. `PVM` specializes the POVM to multiplicative measurable event effects, and its finite first moment acts by the measured value on each effect's range.
These results do not assume finite Hilbert-space dimension.

In finite dimension, the spectral theorem constructs a rank-one sharp measurement from every
self-adjoint operator, with eigenvalues as measurement values. Its first moment reconstructs the
operator; the Born-weighted mean agrees with the analytic trace. Measurable outcome maps push POVMs and PVMs forward, and their Born distributions are the corresponding measure pushforwards. Gibbs energy expectations use the scalar spectral integral, with the finite eigenbasis mean
as a representation theorem.

## General measurable POVMs and PVMs

General measurable-outcome POVMs and PVMs use scalar diagonal measures to encode weak countable
additivity. The Born measure is constructed as a spectral mixture and proved to realize the defining
Born trace probabilities on measurable events. Measurement expectations are Bochner integrals; their
trace representation follows under integrability and a supplied observable first-moment
representation. Discrete and general Born measures share the density spectral-mixture construction; the discrete
PMF is recovered from singleton masses. Strongly normalized effect families construct the general measurable POVM directly;
there is no parallel discrete structure or Born measure.
The common measurement mean is an integral and the finite sum is a representation theorem.
For arbitrary bounded self-adjoint operators, continuous functional calculus and the
Riesz–Markov–Kakutani theorem construct the regular scalar spectral probability measure
and its continuous-test-function trace representation without finite-dimensional assumptions.
The positive-functional construction gives scalar spectral measures of arbitrary vectors with squared-norm total mass and bounded event masses. Density-state spectral measures use the same spectral mixture and trace-integral theorem as general POVMs, and agree with normalized pure-state vector measures.
Finite spectral measurements can be pushed forward to real eigenvalues, merging degenerate labels. The bounded spectral PVM is constructed via cyclic L² extension of continuous functional calculus; indicators yield projections multiplying by event intersection. Its Born measure and first moment use the common POVM API. Instruments, unbounded spectral resolutions and state-update theory remain open.

## Von Neumann entropy

Status: `proved` for the `ENNReal` definition, the trace-class finite-entropy boundary, and the
finite-dimensional specialization.

`QuantumTheory.vonNeumannEntropy` is `ENNReal`-valued because a trace-one density operator can have
infinite entropy. Finiteness is expressed operator-theoretically by
`IsTraceClass (entropyOp ρ)`; the corresponding finite real value is the lossless
`IsTraceClass.realTrace` of `-ρ log ρ`. Eigenvalue and diagonal sums are representation formulas,
and finite dimensionality discharges the entropy-operator trace-class condition automatically.
Multiplication by `k_B` and identification with thermodynamic entropy is a separate physical
postulate.

## Gibbs states and Helmholtz free energy

Status: `proved` for bounded Hamiltonians in finite dimension; pure-point Gibbs states
use a nonempty basis with explicit summability hypotheses rather than a countability typeclass.

The Gibbs layer provides `gibbsOp`, normalized Gibbs states, energy expectation, common-eigenbasis
formulas, the Helmholtz free-energy lower bound, the Gibbs entropy identity, attainment of the bound,
and the equality/uniqueness characterization of the Gibbs minimizer.

The bounded-Hamiltonian `gibbsState` API assumes finite dimensionality: an invertible
compact Gibbs exponential of a bounded Hamiltonian forces a finite-dimensional space.
Separately, `Gibbs/Eigenbasis.lean` already constructs a density state on an
infinite-dimensional Hilbert space from supplied pure-point energies and summable
Boltzmann weights, without defining a Hamiltonian operator.

For a supplied Hilbert basis indexed by natural numbers, count each energy once per
basis vector. At a fixed inverse temperature β, an eventual bound β Eₙ ≥ p log n
with p > 1 implies summability by Mathlib's `Real.summable_one_div_nat_rpow`.
Given the diagonal Boltzmann action, `isTraceClass_heat_of_eventually_log_le`
then yields general trace class; `heatTrace_eq_eigenbasisPartitionFunction_of_basis_action`
identifies its trace. This addresses one β at a time, not automatically the full
[Gibbs hypothesis](https://arxiv.org/pdf/1507.07775#page=7) for every β > 0.

The pinned Mathlib compact symmetric spectral theory and the project's
`Math/OperatorTheory/Spectral/EigenvectorFamily.lean` diagonalize bounded compact
self-adjoint operators. They do not by themselves supply a Hamiltonian eigenbasis
from compact resolvent, a growth bound, or the diagonal heat action. General
unbounded Hamiltonians still require a domain-aware heat-semigroup or
functional-calculus bridge.

## Open work

- add an explicit one-dimensional-range characterization of physical pure states only if downstream
  proofs need that formulation;
- add a projective/ray presentation only if it materially improves public use without duplicating
  expectation or dynamics theory;
- construct heat operators from general semibounded unbounded self-adjoint Hamiltonians
  and relate them to normalized Gibbs density states;
- reuse the canonical density expectation throughout completed Fock/KMS and response layers;
- extend the existing measurable-outcome POVM/PVM and bounded spectral-resolution theory to
  measurement instruments, state updates, and unbounded spectral resolutions.
