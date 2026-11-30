# Quantum density-state architecture

This note records the stable density-state, measurement, entropy, and bounded Gibbs-state architecture.
Lean declarations are authoritative for mathematical semantics; the Python architecture audits enforce
ownership, dependency, dimension, and selected semantic-safety boundaries without pinning incidental
proof text.

## Canonical state model

`QuantumTheory.StateVector H` is the canonical normalized state-vector representative type.
Representatives are useful for wavefunction calculations and are not identified by equality under
global phase.

`QuantumTheory.Postulates` owns `phaseState`, which multiplies a representative by a unit
complex phase and supplies its normalization proof. Density-state and time-evolution results
use this same construction; phase invariance does not identify representatives by vector equality.

The rank-one constructor `pure` uses positivity, general trace-class membership, and the rank-one
trace formula for normalization. `purity_pure` follows from the density-state expectation formula
and the action of the rank-one projection on its normalized vector.

`QuantumTheory.DensityOperator H` is the canonical density-state type. It contains a bounded operator,
positivity, general trace-class membership, and normalization of the canonical complex trace to `1`.
Compactness, self-adjointness, spectral summability, and the real spectral-trace formula are derived. `QuantumTheory.PureState H` is the subtype of density operators represented by
some normalized state vector through the rank-one constructor `pure`, so equality of physical pure
states is ordinary equality of their density operators. For this density model, the existential
rank-one criterion is equivalent to maximal spectral purity:

```lean
IsPureDensity ρ ↔ purity ρ = 1
```

The converse is dimension-independent within the current positive trace-class density model: spectral positivity and trace normalization force the nonzero spectrum to a single eigenvalue
`1`, and the existing spectral reconstruction recovers the corresponding rank-one density operator.
No separate finite-dimensional assumption or parallel pure-state representation is required.

The types are dimension-independent. Finite dimensionality is introduced only at theorem boundaries
that actually require an ordinary finite matrix trace or another genuinely finite construction.

Canonical ownership is feature-based:

- `QuantumTheory/Postulates.lean` owns normalized state-vector representatives, bounded observables,
  and vector-state expectations;
- `QuantumTheory/DensityOperator/` owns density states, the physical `PureState` subtype, rank-one
  embedding, expectation, purity, diagonal formulas, and finite-dimensional specializations;
- `Analysis/Operator/Spectral/` owns scalar spectral measures, cyclic L² integration, and spectral
  projection identities for bounded self-adjoint operators, independently of quantum states;
- `Analysis/Operator/POVM/` owns general positive and projection-valued measures, discrete constructors,
  and first-moment representations;
- `QuantumTheory/POVM/` owns Born probabilities and state-dependent measurement expectations;
- `QuantumTheory/Entropy/` owns von Neumann entropy and its diagonal/finite specializations;
- `QuantumTheory/Gibbs/` owns bounded Gibbs states, energy and free-energy results, entropy,
  equality/minimizer uniqueness, diagonal formulas, and pure-point Gibbs constructions.

Public package entry points are `QuantumTheory.DensityOperator`,
`QuantumTheory.POVM`, and `QuantumTheory.Entropy`. The focused
`QuantumTheory.POVM` umbrella exposes the mathematical `Analysis.Operator.POVM` and `POVM.Born` without
requiring consumers to import all of `QuantumTheory.DensityOperator`.
`QuantumTheory.DensityOperator` also re-exports POVM, but the declarations
remain owned by the corresponding mathematical and quantum measurement leaves.

For implementation code, use `QuantumTheory.DensityOperator.Basic`,
`Analysis.Operator.POVM.Basic`, `QuantumTheory.POVM.Born`, or another narrow
declaration-owning leaf. Importing a broader umbrella does not make its
transitive declarations new canonical owners. Finite-dimensional specializations
remain with the feature they specialize rather than forming a parallel
finite-dimensional state hierarchy.

Analysis/InfiniteSum/Normalization.lean owns Real.normalizedWeight and its scalar
summability, normalization, nonnegativity, and pointwise upper-bound laws. These laws require
no Hilbert basis. Diagonal density construction and pure-point Gibbs probabilities consume
them directly; operator positivity, trace-class membership, and basis action remain with
the density-state modules.

## Pure-state expectations and dynamics

The complex vector-representative expectation is expressed directly using the inner product

```lean
inner ℂ ψ.1 (A.1 ψ.1)
```

For a self-adjoint observable, mathlib's symmetry identity also gives the reversed orientation.
The real observable value reuses the general lossless `ContinuousLinearMap.diagonalExpectationValue`:

```lean
observableExpValue A ψ : ℝ
```

The API proves exact complex recovery and global-phase invariance. The density layer additionally
proves that `pure ψ` is unchanged by multiplication of `ψ` by a unit-modulus scalar and proves the
converse: two normalized representatives define the same rank-one density operator exactly when
they differ by a unit-modulus global phase. The same equivalence is exposed for
`PureState.ofStateVector`. A projective/ray presentation remains optional because the density-backed
`PureState` already has the desired physical equality semantics.

`PureState.observableExpectation` delegates to the canonical density-state observable expectation and
agrees with `observableExpValue` on `PureState.ofStateVector`. Bounded unitary density evolution
preserves `IsPureDensity`; its restriction to `PureState` agrees with evolving a normalized vector
representative first. Schrödinger/Heisenberg expectation equivalence therefore remains a single
density-backed theory rather than a second pure-state implementation.

## Mixed-state expectations

`DensityOperator.expectation` is the canonical complex-linear expectation functional on bounded
operators, defined by the general trace-class formula

```lean
ρ.expectation A = (ρ.isTraceClass.comp_right A).trace
```

The spectral eigenvalue expansion is exposed separately by
`DensityOperator.expectation_eq_spectral_tsum`; it is a representation theorem rather than the
definition of expectation. For `Observable H`,

```lean
DensityOperator.observableExpectation : ℝ
```

is the canonical real-valued mixed-state API, with an exact embedding theorem back into the complex
expectation.

For a rank-one density operator, the complex and real density-state expectations agree with the
corresponding vector-state expectations.

Architecture CI enforces unique ownership of the public pure-state and density-state real expectation
APIs. It does not require a particular proof helper or literal implementation body.

## Countable diagonal foundation

The generic diagonal theory is countable rather than finite-dimensional. The canonical trace
expectation and its spectral representation are owned by `DensityOperator/Expectation.lean`.
The diagonal-formula layer derives its `HasSum`, `Summable`, complex `tsum`, and real observable
`tsum` formulas directly from the general trace-class diagonal series. No density-specific
square-root/Hilbert--Schmidt bridge is part of the public API.

These modules must remain free of accidental `[FiniteDimensional ...]` and `[Fintype ...]`
assumptions. The density umbrella exports the canonical diagonal formula module.

For a Hamiltonian, `Gibbs/EigenbasisExpectation.lean` exposes the countable common-eigenbasis
`HilbertBasis`/`tsum` theorem as the generic foundation. Architecture CI requires that foundation to
exist, but it does not inspect the proof strategy used by a finite corollary.

## Discrete measurements

`POVM H M` supports arbitrary measurable outcome spaces; countable strongly normalized effect families construct this same type. The scalar boundary is intentionally split
into semantic types:

- `probNNReal P ρ m : NNReal` as the canonical nonnegative probability;
- `bornPMF P ρ : PMF M` as the normalized countable family.

Architecture CI enforces unique ownership of `probNNReal` and `bornPMF`. It also retains one semantic
semantic requirement for the Born measure: physical real values flow through
`diagonalExpectationValue` and must not be defined by directly discarding an imaginary component with
`.re`.

This is different from a proof snapshot. The check protects a deliberately lossless physical-scalar
boundary rather than a particular theorem sequence.

## Entropy

`QuantumTheory.vonNeumannEntropy` is `ENNReal`-valued so genuine divergence can be represented without
a junk finite value. `entropyOp ρ = -ρ log ρ` is defined through continuous functional calculus. In
finite dimensions entropy is automatically finite and the finite formulas are feature-owned
specializations of the same state model.

## Gibbs states and free energy

Scalar Gibbs inequalities, summable-family entropy comparison, and their equality conditions belong to
Analysis/Inequalities/Gibbs.lean under Real. Bounded operator free-energy results and
countable probability-distribution variational and uniqueness results use this mathematical owner directly.
Normalization, positive comparison weights, and energy summability remain explicit hypotheses.
Equality forces saturation of the comparison mass and logarithmic bounds; zero probabilities are
allowed in the hypotheses. Operator-specific Peierls equality and spectral completeness remain downstream.


For a bounded self-adjoint Hamiltonian `hamiltonian`, `gibbsOp hamiltonian β` is defined by continuous functional
calculus as `exp (-β hamiltonian)`. The public bounded `gibbsState` API assumes finite dimensionality
directly; compactness, spectral summability, and strictly positive trace are derived internally.

`Gibbs/Boltzmann.lean` owns real energy-level weights and probabilities independently of
Hilbert spaces; `Gibbs/Eigenbasis.lean` constructs density operators from those scalar data.
It also owns transport between energy bases with the same energy labels: a bounded map carrying
one basis to the other intertwines the Gibbs density operators, and a linear isometry equivalence
preserves expectations when observables are pulled back by its inverse. Statistics-specific Fock
layers supply the basis correspondence and isometry; the Gibbs layer does not construct them.
`Gibbs/HeatOperator.lean` identifies this state with `gibbsState` when the basis diagonalizes
the bounded Hamiltonian, and identifies the spectral trace of its heat operator with the
partition sum. Bounded Gibbs entropy uses this equality and the canonical identity in
`Gibbs/EigenbasisEntropy.lean`. Eigenvector action of the bounded state belongs to
`Gibbs/State.lean`, independently of entropy.
`Gibbs/DistributionVariational.lean` and `Gibbs/DistributionUniqueness.lean` prove
Gibbs free-energy minimality and uniqueness for normalized energy-level distributions,
without introducing a Hilbert space or an operator representation.

For `β > 0`, the Helmholtz lower bound is attained exactly by the canonical Gibbs state under the
same finite-dimensional and nontrivial-space assumptions. Pure-point spectral data provide a
separate state-level Gibbs construction when the Boltzmann weights are summable.

For bounded Hamiltonians, an invertible compact Gibbs exponential requires finite dimensionality.
Genuine infinite-dimensional Gibbs states therefore require the separate unbounded/domain-aware line
or explicit pure-point spectral data.

The Hamiltonian energy mean is `hamiltonian.measurementExpectation ρ`, the spectral PVM Born integral
of a bounded Hamiltonian in a density state, without a finite-dimensional restriction. The generic
`measurementExpectation_eq_observableExpectation` theorem gives the analytic real trace expectation;
countable pure-point energy series retain their existing scope. Architecture CI protects ownership and
the countable diagonal foundation, not the exact source expression used to define or prove each
specialization.

## Finite-dimensional specialization

Finite-dimensional code uses the same `DensityOperator` type. `DensityOperator/Finite.lean` and
`Entropy/Finite.lean` provide the ordinary trace and finite-sum specializations. There is no parallel
finite-dimensional state or measurement hierarchy.

The guiding rule is:

```text
dimension-independent state/expectation semantics
                ↓
countable spectral/diagonal foundation
                ↓
finite-dimensional corollaries where finiteness is genuinely required
```

## CI-enforced architecture boundary

The blocking source audit runs `python3 scripts/check_architecture.py` and dispatches
`scripts/check_architecture_graphs.py` and `scripts/check_source_contracts.py`.
The former reads `scripts/architecture/second_quantization.json` and
`scripts/architecture/source_topology.json`; the latter checks selected
current-state files and import contracts in `scripts/architecture/source_contracts.json`.
These are *source-level* checks, not Lean semantic elaboration.

The scoped `quantumStateResponseManyBodyThermal` import DAG records the intended
implementation dependency direction:

```text
Postulates -> DensityOperator -> Entropy -> Gibbs -> LinearResponse
                         |            |                     |
                         +-> POVM ----+---------------------+
                                                               -> SecondQuantization.Common.Thermal
```

The actual graph permits imports only from an upstream layer into a downstream
implementation layer (and within a layer). In particular, generic density-state,
measurement, entropy, Gibbs, and response implementations must not depend on
`SecondQuantization.Common.Thermal`, nor may `DensityOperator` implementations
import downstream Gibbs/response code. The Common thermal implementation *may*
consume generic Gibbs and linear-response results, but the reverse is forbidden.

This is deliberately **not** a rule about the public umbrella:
`QuantumTheory/DensityOperator.lean` imports the `QuantumTheory.POVM`
umbrella, while the `DensityOperator/` *implementation directory* does not depend on POVM.
The scoped graph excludes these umbrella files; ordinary implementation modules
still follow the state-to-measurement dependency direction.

The local-only compiled investigations `scripts/CheckSemanticBoundaries.lean`
and `scripts/CheckArchitecture.lean` inspect elaborated declarations when
needed; neither is part of this pull-request source-audit gate. This audit does
not establish unique declaration ownership, exact definition bodies, or
dimension independence by lexical analysis. Those require Lean statements,
elaborated-environment checks, or focused review.

## Scope boundaries

The current API does not yet provide a projective/ray pure-state presentation, unbounded operator-valued spectral resolutions, a full Schatten-ideal hierarchy, unbounded observables in the
bounded core, or thermodynamic limits. An
explicit one-dimensional-range predicate for pure density operators is likewise unnecessary for the
current maximal-purity characterization and should be introduced only if it becomes a useful public
formulation. These extensions should build on the canonical state and expectation APIs rather than
introduce parallel public state types.
