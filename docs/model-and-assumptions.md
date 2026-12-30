# Models and assumptions

This document records the physical models used by the project and the assumptions represented by
the current Lean APIs. Module ownership is described in the track roadmaps and architecture notes.

## Quantum-mechanical foundation

### Pure states and observables

- A normalized pure-state representative belongs to `Metric.sphere (0 : H) 1` in a complex Hilbert space.
- Physical states are `QuantumTheory.DensityOperator H`; `QuantumTheory.IsPureDensity ρ`
  asserts that the state equals `QuantumTheory.pure ψ` for some normalized representative `ψ`.
- An observable is a bounded self-adjoint operator `QuantumTheory.Observable H`.
- The vector-representative expectation is the inner product `inner ℂ ψ.1 (A.1 ψ.1)`.
- Unit-modulus global phases leave `QuantumTheory.pure ψ` unchanged, and
  `QuantumTheory.pure_eq_iff_exists_phase` proves that two normalized representatives define the
  same rank-one density operator exactly when they differ by such a phase. No separate pure-state
  subtype or projective/ray quotient is needed.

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
Compactness, self-adjointness, spectral summability, and spectral trace `1` are derived. Pure and mixed states use the same `DensityOperator H`; purity is a predicate on that type.

The model is dimension-independent. Purity is the lossless real trace `Tr(ρ²)`. Its characterization is
`QuantumTheory.isPureDensity_iff_purity_eq_one`; in finite dimensions,
`DensityOperator.expectation_op` together with `DensityOperator.expectation_eq_linearMap_trace` identifies the ordinary matrix trace `Tr(ρ²)` with the same dimension-independent purity API.

`QuantumTheory.pure` maps a unit vector to the rank-one projector `|ψ⟩⟨ψ|`. It is the **ray**, not
its representative, that corresponds one-to-one to a pure density operator
([Simon et al., §II, Eqs. (2.1)–(2.3)](https://arxiv.org/pdf/0808.0779#page=2)).
This is not purification of a mixed state on a larger Hilbert space.

### Measurements

`POVM H M` represents a measurement on an arbitrary measurable outcome space.
Strongly normalized positive effect families construct this same type, and countable singleton
probabilities are the singleton cases of `QuantumTheory.bornProbability`.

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
operator from these scalar data and a Hilbert basis. The canonical APIs are listed below.

```text
eigenbasisBoltzmannWeight
eigenbasisPartitionFunction
eigenbasisGibbsProbability
eigenbasisGibbsDensityOperator
```

The partition sum, probabilities and density operator require `EigenbasisGibbsSummable`.
The distribution-level Gibbs variational principle and equality characterization in
`QuantumTheory.Gibbs.DistributionVariational` use normalized distributions with finite
absolute mean energy and finite Shannon entropy. For a finite spectral index,
`eigenbasisGibbsSummable_of_finite` supplies the summability proof to the same
`eigenbasisGibbsDensityOperator` constructor; no finite-only density-state wrapper is needed.

The Helmholtz free-energy theorem proves the Gibbs lower bound under its stated hypotheses, and the
bounded-Hamiltonian Gibbs state satisfies the corresponding entropy identity. For `β > 0`, equality
in the Helmholtz bound holds exactly for the canonical Gibbs state under the same finite-dimensional
and nontrivial-space assumptions.

A bounded Hamiltonian cannot yield a compact Gibbs exponential in infinite dimension:
the exponential is invertible, so compactness forces finite dimensionality. This is why
the bounded `gibbsState` API assumes finite dimension. In infinite dimension, summable
pure-point spectral data already construct a density state without a Hamiltonian operator.
A [lower-bounded self-adjoint partial operator](roadmaps/operator-algebra.md#heat-operators-and-gibbs-states)
has a bounded positive heat operator at `β > 0`. Its trace class is a separate
condition for Gibbs normalization. Infinite-volume limits remain open.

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
  factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
SecondQuantization.Fermionic.
  iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
SecondQuantization.Fermionic.
  twoPointDysonSeries_eq_connectedTwoPointDysonSeries_mul_normalizedDysonPartitionSeries
```

The first two allow finite families of even-width vertices. At every order
the formal log coefficients apply for any real `β`; the matching derivatives
at zero coupling require `β ≥ 0`. The third uses number-conserving vertices
of any fixed even width `2r` and `β ≥ 0`. Factoring out the normalized zero-field series
identifies the connected two-field series; this does not put the thermal state in the vacuum.

The statistics-independent moment boundary compares `PowerSeries.egfCoeff Z S.card` directly
with `Finpartition.momentFromCumulant κ S` for a function `κ` vanishing on the empty support.
The empty set already forces `Z(0) = 1`. Finite-mode fermionic external-subset moments and connected source cumulants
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

The finite-Gibbs pairing theorem constrains an ordered operator family, not every
moment of the state. Only fields with at least three successors need thermal rotation,
nonzero denominators and scalar exchange brackets with all later fields:

```lean
SecondQuantization.Common.BlochDeDominicis.finiteGibbsExpectation_prod_eq_sum_pairing
```

The generic pairing recursion is independent of occupation bases and finite-dimensional traces.
Concrete specializations include the finite-configuration Hilbert/Gibbs route and the
free-boson grand-canonical route. For arbitrary modes,
`grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` requires only convergence of the
free grand partition sum: positive scaled gaps `β(εᵢ − μ)` and summable one-particle
weights. It does not cover sharp particle-number states.

## Second-quantization representations

- `AlgebraicFock Config` is a finite-support algebraic representation.
- `FiniteHilbertFock Config` is the Euclidean Hilbert realization used when `Config` is finite.
- `Fermionic.CompletedFockSpace Mode` is the completed Hilbert representation
  `ℓ²(Fermionic.Occupation Mode, ℂ)` and does not require a finite mode type.
- For either occupation type, `Common.completedHilbertBasis` consists of the vectors
  `Common.completedBasisState`. The dense injection `Common.algebraicToCompleted`
  preserves each finite-support vector's occupation coordinates.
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
| Normalized pure-state representative | `Metric.sphere (0 : H) 1` | Mathlib |
| Pure density predicate | `QuantumTheory.IsPureDensity ρ` | `QuantumTheory/DensityOperator/Pure.lean` |
| Bounded observable | `QuantumTheory.Observable H` | `QuantumTheory/Postulates.lean` |
| Rank-one expectation formula | `DensityOperator.expectation_pure` | `QuantumTheory/DensityOperator/Expectation.lean` |
| Density state | `QuantumTheory.DensityOperator H` | `QuantumTheory/Postulates.lean` |
| Born event probability | `QuantumTheory.bornProbability` | `QuantumTheory/Postulates.lean` |
| Density-state expectation | `DensityOperator.expectation` | `QuantumTheory/DensityOperator/Expectation.lean` |
| Pure-state projector | `QuantumTheory.pure` | `QuantumTheory/DensityOperator/Pure.lean` |
| Measurable POVM | `POVM H M` | `Math/OperatorTheory/POVM/Basic.lean` |
| Von Neumann entropy | `QuantumTheory.vonNeumannEntropy` | `QuantumTheory/Entropy.lean` |
| Gibbs operator | `QuantumTheory.gibbsOp` | `QuantumTheory/Gibbs/State.lean` |
| Gibbs state | `QuantumTheory.gibbsState` | `QuantumTheory/Gibbs/State.lean` |
| Energy-eigenbasis Gibbs state | `QuantumTheory.eigenbasisGibbsDensityOperator` | `QuantumTheory/Gibbs/Eigenbasis.lean` |
| Energy expectation | `Observable.measurementExpectation` | `QuantumTheory/POVM/SpectralResolution.lean` |
| Algebraic Fock core | `SecondQuantization.Common.AlgebraicFock` | `SecondQuantization/Common/Algebra/AlgebraicFock.lean` |
| Completed fermionic Fock space | `SecondQuantization.Fermionic.CompletedFockSpace` | `SecondQuantization/Fermionic/CompletedSpace/Basic.lean` |
| Algebraic-to-completed Fock inclusion | `SecondQuantization.Common.algebraicToCompleted` | `SecondQuantization/Common/CompletedSpace/Basic.lean` |
| Completed single-mode number projection | `SecondQuantization.Fermionic.completedNumberOperator` | `SecondQuantization/Fermionic/CompletedSpace/Basic.lean` |
| Finite Hilbert Fock realization | `SecondQuantization.Common.FiniteHilbertFock` | `SecondQuantization/Common/Algebra/FiniteHilbertOperator.lean` |
| Finite Gibbs expectation | `SecondQuantization.Common.finiteGibbsExpectation` | `SecondQuantization/Common/Thermal/FiniteGibbsExpectationBridge.lean` |
| Perfect pairing | `Combinatorics.PerfectPairing` | `Math/Combinatorics/PerfectPairing.lean` |
| Generic thermal pairing recursion | `ExpectationPairingRecursion` | `SecondQuantization/Common/Thermal/BlochDeDominicis/ExpectationRecursion.lean` |
