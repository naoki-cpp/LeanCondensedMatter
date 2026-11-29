# Models and assumptions

This document records the physical models used by the project and the assumptions represented by
the current Lean APIs. Module ownership is described in the track roadmaps and architecture notes.

## Quantum-mechanical foundation

### Pure states and observables

- A normalized pure-state representative is `QuantumTheory.StateVector H` in a complex Hilbert space.
- A physical pure state is `QuantumTheory.PureState H`, a density operator known to equal
  `QuantumTheory.pure ψ` for some normalized representative `ψ`.
- An observable is a bounded self-adjoint operator `QuantumTheory.Observable H`.
- The vector-representative expectation is the inner product `inner ℂ ψ.1 (A.1 ψ.1)`.
- Unit-modulus global phases leave `QuantumTheory.pure ψ` unchanged, and
  `QuantumTheory.pure_eq_iff_exists_phase` proves that two normalized representatives define the
  same rank-one density operator exactly when they differ by such a phase. The corresponding result
  for physical pure states is `PureState.ofStateVector_eq_iff_exists_phase`. A separate
  projective/ray quotient presentation is not part of the current API.

### Spin-1/2 polarization

- `QuantumTheory.SpinHalf.SpinSpace` is the real three-dimensional spin-component space. Unit vectors may be interpreted as pure
  polarization directions; arbitrary vectors retain the linear structure needed by spin components
  and response tensors.
- `QuantumTheory.SpinHalf.spinMatrix ℏ` is the real-linear spin-1/2 vector observable
  `n ↦ S(n) = ℏ (n · σ) / 2`. The Schwartz and finite-lattice spin-current realizations preserve
  this real-linearity in the spin-space component.
- `InternalSpace.PauliAxis` labels the Pauli representation basis only. It is not the type of a
  spin-component vector.

### Density states

`QuantumTheory.DensityOperator H` is the canonical density-state representation. Its stored data are a
positive bounded operator with general trace-class membership and canonical complex trace `1`.
Compactness, self-adjointness, spectral summability, and spectral trace `1` are derived. Physical pure states form the subtype `QuantumTheory.PureState H`; arbitrary mixed states
are represented directly by `DensityOperator H`.

The model is dimension-independent. The canonical purity characterization is
`QuantumTheory.isPureDensity_iff_purity_eq_one`; in finite dimensions,
`QuantumTheory.DensityOperator.linearMap_trace_sq_eq_purity` identifies the ordinary matrix-trace
quantity `Tr(ρ²)` with the same dimension-independent purity API.

`QuantumTheory.pure` embeds a normalized state-vector representative as the rank-one projector
`|ψ⟩⟨ψ|`. This is not purification of a mixed state on an enlarged Hilbert space.

### Measurements

`QuantumTheory.POVM H M` represents a measurement on an arbitrary measurable outcome space.
Strongly normalized positive effect families construct this same type, and countable singleton
probabilities are given by `QuantumTheory.probNNReal`.

The measurement model permits continuous outcomes. The bounded self-adjoint spectral PVM is constructed by extending continuous functional calculus to cyclic L²; instruments and unbounded spectral resolutions remain outside this model.

### Entropy

`QuantumTheory.vonNeumannEntropy` is the eigenvalue sum of `-λ log λ` with codomain `ENNReal`.
Infinite entropy is represented by `⊤`. In finite dimensions the entropy is proved finite and its
real value is obtained through `.toReal`.

Boltzmann’s principle, identifying `k_B` times von Neumann entropy with thermodynamic entropy, is a
physical postulate and is not formalized as an equality in this project.

## Gibbs states and equilibrium

For a bounded Hamiltonian `hamiltonian`, the project defines

```text
gibbsOp hamiltonian β = exp (-β hamiltonian)
```

through continuous functional calculus. The bounded-Hamiltonian `gibbsState` API is explicitly
finite-dimensional; compactness and spectral summability of the Gibbs operator, together with its
positive nonzero trace, are derived internally.

`QuantumTheory.Gibbs.Boltzmann` owns the scalar Boltzmann weights, partition sum,
normalized probabilities, and summability conditions; none requires a Hilbert space.
For a complete energy eigenbasis, `QuantumTheory.Gibbs.Eigenbasis` constructs the density
operator from these scalar data and a Hilbert basis. The canonical APIs are

```text
eigenbasisBoltzmannWeight
eigenbasisPartitionFunction
eigenbasisGibbsProbability
eigenbasisGibbsDensityOperator
```

with `EigenbasisGibbsSummable` as the explicit state-existence hypothesis.
The distribution-level Gibbs variational principle and equality characterization are owned by
`QuantumTheory.Gibbs.DistributionVariational` and `QuantumTheory.Gibbs.DistributionUniqueness`;
they require only energy levels and normalized probability weights. For a finite spectral index,
`eigenbasisGibbsSummable_of_finite` supplies the summability proof to the same
`eigenbasisGibbsDensityOperator` constructor; no finite-only density-state wrapper is needed.

The Helmholtz free-energy theorem proves the Gibbs lower bound under its stated hypotheses, and the
bounded-Hamiltonian Gibbs state satisfies the corresponding entropy identity. For `β > 0`, equality
in the Helmholtz bound holds exactly for the canonical Gibbs state under the same finite-dimensional
and nontrivial-space assumptions.

A bounded Hamiltonian cannot yield a compact Gibbs exponential in infinite dimension:
the exponential is invertible, so compactness forces finite dimensionality. This is why
the bounded `gibbsState` API assumes finite dimension. In infinite dimension, summable
pure-point spectral data already construct a density state without a Hamiltonian operator;
identifying a general unbounded Hamiltonian with a heat operator requires a separate
domain-aware functional-calculus or semigroup theorem. Infinite-volume limits remain open.

## Finite-temperature linked-cluster theory

### Physical target

The linked-cluster theorem states that the perturbative expansion of `log Z` contains only connected
contributions. The project separates three levels:

1. a combinatorial moment–cumulant theory over finite set partitions;
2. formal or coefficientwise perturbative identities;
3. analytic finite-dimensional partition-function identities near zero coupling.

For the finite-mode fermionic theory, the canonical public endpoints are

```lean
SecondQuantization.Fermionic.
  factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedQuarticWickDiagramAmplitude
SecondQuantization.Fermionic.
  iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedQuarticWickDiagramAmplitude
SecondQuantization.Fermionic.
  partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries
```

The first theorem is purely formal/coefficientwise. The second identifies derivatives of the genuine
finite-dimensional normalized log partition function with the same connected quartic Wick-diagram
amplitudes. The third is the two-external-leg analogue after division by the zero-external-leg Dyson
partition series. This is a formal partition-function quotient, not a claim that the
thermal state is the vacuum.

The statistics-independent normalized moment boundary is expressed by
`Combinatorics.NormalizedSetFunction`, `Combinatorics.powerSeriesMomentSetFunction`, and
`Combinatorics.MultiplicativeWeight`. The zero-source linked-cluster theorem uses these objects
directly. Finite-mode fermionic external-subset moments and connected source cumulants
are formal Dyson series, with Koszul-signed partition weights. The arbitrary-external
physical-H connected identity assumes `0 ≤ β` and allows arbitrary real `μ`; see the
[linked-cluster roadmap](roadmaps/linked-cluster-theorem.md#arbitrary-finite-external-insertions-and-source-cumulants).
A distinct analytic source-functional representation and source derivatives remain open.

The formal/combinatorial core does not assert convergence of an infinite-volume perturbation series
or existence of a thermodynamic limit.

### Hilbert-space scope

The long-term physical model is a countable lattice or infinite-mode Fock representation. Current
analytic linked-cluster results use finite-dimensional realizations. Extending them requires the
completed-space and unbounded-operator program, not a second density-state API.

## Bloch–de Dominicis theory

The pairing theorem applies to free or quasifree Gaussian thermal states. It does not state that an
arbitrary interacting Gibbs state has a pairing-only moment expansion. The canonical finite-Gibbs
endpoint is

```lean
SecondQuantization.Common.BlochDeDominicis.finiteGibbsExpectation_prod_eq_sum_pairing
```

The generic pairing recursion is independent of occupation bases and finite-dimensional traces.
Concrete specializations include the finite-configuration Hilbert/Gibbs route and the
infinite-occupation free-boson grand-canonical route. The latter proves fixed-length
ordered-product summability, KMS rotation, and the pairing theorem
`grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` under the explicit gap condition
`0 < β * (ε i - μ)` for each mode. No finite bosonic occupation basis is assumed;
interacting and sharp-particle-number Gibbs states are not covered by this pairing theorem.

## Second-quantization representations

- `AlgebraicFock Config` is a finite-support algebraic representation.
- `FiniteHilbertFock Config` is the Euclidean Hilbert realization used when `Config` is finite.
- `Fermionic.CompletedFockSpace Mode` is the completed Hilbert representation
  `ℓ²(Fermionic.Occupation Mode, ℂ)` and does not require a finite mode type.
- `Fermionic.algebraicToCompleted` embeds the finite-support fermionic core injectively with dense
  range while preserving occupation coordinates.
- `Fermionic.completedNumberOperator` is a bounded occupation-coordinate projection and agrees with
  the algebraic number operator on the full finite-support core.
- Matrix coefficients in the algebraic layer are coordinate evaluations, not automatically
  Hilbert-space inner products.
- Bosonic creation, annihilation, and number operators are generally unbounded on completed Fock
  space. They must not be exposed as bounded continuous operators without a boundedness proof.
- Infinite-mode free Hamiltonians and total number operators may be unbounded in the fermionic
  completed representation. The current free diagonal line supplies explicit `LinearPMap` domains
  and analytic results for its supported operators; completion alone does not supply such domains
  automatically.

The current boundary for completed operators, trace-class Gibbs states, finite-mode compatibility,
and later thermodynamic limits is documented in
[`roadmaps/completed-space-and-infinite-mode.md`](roadmaps/completed-space-and-infinite-mode.md).

## Assumptions by target

### Formal linked-cluster and cumulant results

- All indexing sets used by a coefficient are finite.
- Moment and cumulant families are supplied algebraically.
- Convergence and thermodynamic limits are outside the statement.

### Finite Gibbs and Bloch–de Dominicis results

- The configuration type is finite and nonempty where a normalized Gibbs state is required.
- The generic pure-point Boltzmann summability condition is automatic on the finite index.
- The algebraic operator is transported to the finite Hilbert realization before applying the
  density-state expectation.

### Infinite-dimensional density states

- The state operator is positive and trace class; compactness, self-adjointness, and spectral
  summability follow from the general operator theory.
- Bounded observables are used.
- Entropy may be infinite unless an additional summability theorem applies.

### Completed infinite-mode Fock theory

- Completion is represented independently of any Hamiltonian or thermal state.
- A continuous-linear-map operator requires an explicit norm bound.
- An unbounded operator requires an explicit domain and a domain-aware operator type.
- A Gibbs state requires separate spectral or partition-weight summability hypotheses.
- Thermodynamic limits require a separately stated directed system, topology, and uniform estimates.

## Physics-to-Lean dictionary

| Physical notion | Lean counterpart | Primary module |
|---|---|---|
| Normalized pure-state representative | `QuantumTheory.StateVector H` | `QuantumTheory/Postulates.lean` |
| Physical pure state | `QuantumTheory.PureState H` | `QuantumTheory/DensityOperator/PureState.lean` |
| Bounded observable | `QuantumTheory.Observable H` | `QuantumTheory/Postulates.lean` |
| Vector-state expectation | `inner ℂ ψ.1 (A.1 ψ.1)` | `QuantumTheory/Postulates.lean` |
| Density state | `QuantumTheory.DensityOperator H` | `QuantumTheory/DensityOperator.lean` |
| Density-state expectation | `DensityOperator.expectation` | `QuantumTheory/DensityOperator/Expectation.lean` |
| Pure-state projector | `QuantumTheory.pure` | `QuantumTheory/DensityOperator/Pure.lean` |
| Measurable POVM | `QuantumTheory.POVM H M` | `QuantumTheory/POVM/Basic.lean` |
| Born probability | `QuantumTheory.probNNReal` | `QuantumTheory/POVM/Born.lean` |
| Von Neumann entropy | `QuantumTheory.vonNeumannEntropy` | `QuantumTheory/Entropy.lean` |
| Gibbs operator | `QuantumTheory.gibbsOp` | `QuantumTheory/Gibbs/State.lean` |
| Gibbs state | `QuantumTheory.gibbsState` | `QuantumTheory/Gibbs/State.lean` |
| Energy-eigenbasis Gibbs state | `QuantumTheory.eigenbasisGibbsDensityOperator` | `QuantumTheory/Gibbs/Eigenbasis.lean` |
| Energy expectation | `Observable.measurementExpectation` | `QuantumTheory/POVM/SpectralResolution.lean` |
| Algebraic Fock core | `SecondQuantization.Common.AlgebraicFock` | `SecondQuantization/Common/Algebra/AlgebraicFock.lean` |
| Completed fermionic Fock space | `SecondQuantization.Fermionic.CompletedFockSpace` | `SecondQuantization/Fermionic/CompletedSpace/Basic.lean` |
| Algebraic-to-completed Fock inclusion | `SecondQuantization.Fermionic.algebraicToCompleted` | `SecondQuantization/Fermionic/CompletedSpace/Basic.lean` |
| Completed single-mode number projection | `SecondQuantization.Fermionic.completedNumberOperator` | `SecondQuantization/Fermionic/CompletedSpace/Basic.lean` |
| Finite Hilbert Fock realization | `SecondQuantization.Common.FiniteHilbertFock` | `SecondQuantization/Common/Algebra/FiniteHilbertOperator.lean` |
| Finite Gibbs expectation | `SecondQuantization.Common.finiteGibbsExpectation` | `SecondQuantization/Common/Thermal/FiniteGibbsExpectationBridge.lean` |
| Perfect pairing | `Combinatorics.PerfectPairing` | `Combinatorics/PerfectPairing.lean` |
| Generic thermal pairing recursion | `ExpectationPairingRecursion` | `SecondQuantization/Common/Thermal/BlochDeDominicis/ExpectationRecursion.lean` |
