# Quantum density-state architecture

This note records the stable density-state, measurement, entropy, and bounded Gibbs-state architecture.
Lean declarations determine the implemented statements. Their mathematical and physical
justification remains a separate question. The Python architecture audits enforce source-level
import and file contracts; declaration ownership and semantic hypotheses require inspection
of the Lean statements or focused local compiled audits.

## Canonical state model

Normalized vector representatives belong to Mathlib's unit sphere `Metric.sphere (0 : H) 1`.
They are computational representatives, not an independent physical state type. The rank-one density
construction identifies phase-related representatives. Vector evolution is direct application of the
free propagator, rather than a second state evolution API.

The rank-one constructor `pure` uses positivity, general trace-class membership, and the rank-one
trace formula for normalization. `purity_pure` follows from the density-state expectation formula
and the action of the rank-one projection on its normalized vector.

`QuantumTheory.DensityOperator H` is the canonical density-state type. It contains a bounded operator,
positivity, general trace-class membership, and normalization of the canonical complex trace to `1`.
Compactness, self-adjointness, spectral summability, and the real spectral-trace formula are derived. `QuantumTheory.IsPureDensity ρ` is the predicate that a density operator is represented by
some normalized vector through the rank-one constructor `pure`. Physical pure states have the same
state type and equality as all density operators. For this density model, the existential
rank-one criterion is equivalent to maximal purity, where purity is `Tr(ρ²)`:

```lean
IsPureDensity ρ ↔ purity ρ = 1
```

The converse is dimension-independent within the current positive trace-class density model: spectral positivity and trace normalization force the nonzero spectrum to a single eigenvalue
`1`, and the existing spectral reconstruction recovers the corresponding rank-one density operator.
No separate finite-dimensional assumption or parallel pure-state representation is required.

The types are dimension-independent. Finite dimensionality is introduced only at theorem boundaries
that actually require an ordinary finite matrix trace or another genuinely finite construction.

Canonical ownership is feature-based:

- `QuantumTheory/Postulates.lean` defines density states, bounded observables, the Born trace probability,
  and unitary conjugation of states; it imports only mathematical foundations;
- `QuantumTheory/DensityOperator/` owns derived density-state properties, rank-one projectors, expectation, purity predicates and formulas,
  diagonal formulas, and finite-dimensional specializations;
- `Math/OperatorTheory/Spectral/` owns scalar spectral measures, cyclic L² integration, and spectral
  projection identities for bounded self-adjoint operators, independently of quantum states;
- `Math/OperatorTheory/POVM/` owns general positive and projection-valued measures, discrete constructors,
  and first-moment representations;
- `QuantumTheory/POVM/` owns Born probabilities and state-dependent measurement expectations;
- `QuantumTheory/Entropy/` owns von Neumann entropy and its diagonal/finite specializations;
- `QuantumTheory/Gibbs/` owns bounded Gibbs states, energy and free-energy results, entropy,
  equality/minimizer uniqueness, diagonal formulas, and pure-point Gibbs constructions.

Public package entry points are `QuantumTheory.DensityOperator`,
`QuantumTheory.POVM`, and `QuantumTheory.Entropy`. The focused
`QuantumTheory.POVM` umbrella exposes the mathematical `OperatorTheory.POVM` and `POVM.Discrete` without
requiring consumers to import all of `QuantumTheory.DensityOperator`.
`QuantumTheory.DensityOperator` also re-exports POVM, but the declarations
remain owned by the corresponding mathematical and quantum measurement leaves.

For physical postulates, use `QuantumTheory.Postulates`; for derived implementation code, use `QuantumTheory.DensityOperator.Basic`,
`OperatorTheory.POVM.Basic`, `QuantumTheory.POVM.Discrete`, or another narrow
declaration-owning leaf. Importing a broader umbrella does not make its
transitive declarations new canonical owners. Finite-dimensional specializations
remain with the feature they specialize rather than forming a parallel
finite-dimensional state hierarchy.

Math/Analysis/InfiniteSum/Normalization.lean owns Real.normalizedWeight and its scalar
summability, normalization, nonnegativity, and pointwise upper-bound laws. These laws require
no Hilbert basis. Diagonal density construction and pure-point Gibbs probabilities consume
them directly; operator positivity, trace-class membership, and basis action remain with
the density-state modules.

## Pure-state representatives and dynamics

The density operator is the physical state. A normalized vector is a computational representative:
`pure ψ` constructs its rank-one density operator, and `DensityOperator.expectation_pure` recovers
the diagonal matrix element. Reality for self-adjoint operators follows from the general reality theorem.
There is no separate vector-state or pure-state expectation API.

Two unit vectors define the same density operator exactly when they differ by a global phase.
Mathlib's `InnerProductSpace.exists_of_rankOne_eq_rankOne` gives proportionality; normalization
forces the scalar to have unit modulus. Purity is expressed by `IsPureDensity`, not a separate state type.
Unitary density evolution preserves purity and commutes with the map from unit vectors to rank-one projectors
(`unitaryConjugate_pure` and `IsPureDensity.unitaryConjugate`), independently of the
Hamiltonian generating the unitary.

## Density-state expectations

`DensityOperator.expectation` is the canonical complex-linear expectation functional on bounded
operators, defined by the general trace-class formula

```lean
ρ.expectation A = (ρ.isTraceClass.comp_right A).trace
```

The spectral eigenvalue expansion is exposed separately by
`DensityOperator.hasSum_expectation_term`; it is a representation theorem rather than the
definition of expectation. For `Observable H`, `DensityOperator.expectation_isSelfAdjoint_of_isSymmetric` proves reality.
Real-valued consumers transport the proved-real scalar with `Complex.selfAdjointEquiv`; the
inverse coercion is `Complex.coe_selfAdjointEquiv`. There is no separate real expectation definition.

For a rank-one density operator, the complex and real density-state expectations agree with the
corresponding vector-state expectations.

The optional local compiled architecture audit can check ownership of the density-state expectation
and reality theorems.

## Arbitrary-index diagonal foundation

The generic diagonal theory accepts a Hilbert basis indexed by an arbitrary type, without
`Countable`, `Fintype`, or finite-dimensional hypotheses. Summability of the trace-class
weights controls the nonzero support; the entire basis need not be countable. The canonical trace
expectation and its spectral representation are owned by `DensityOperator/Expectation.lean`.
The diagonal-formula layer derives its `HasSum`, `Summable`, complex `tsum`, and real observable
`tsum` formulas directly from the general trace-class diagonal series. No density-specific
square-root/Hilbert--Schmidt bridge is part of the public API.

These modules must remain free of accidental `[FiniteDimensional ...]` and `[Fintype ...]`
assumptions. The density umbrella exports the canonical diagonal formula module.

`DensityOperator/Diagonal.lean` owns the common-eigenbasis `HasSum` theorem for any bounded
observable. Its sum and convergence corollaries follow directly, independently of Gibbs weights.
Ownership of this theorem can be checked by the local compiled architecture audit.

## Discrete measurements

`POVM H M` supports arbitrary measurable outcome spaces; countable strongly normalized effect families construct this same type. The scalar boundary is intentionally split
into semantic types:

- `bornProbability P ρ B hB : NNReal` as the probability of a measurable event, including singleton outcomes;
- `bornPMF P ρ : PMF M` as the normalized countable family.

`bornProbability` is defined in `QuantumTheory.Postulates` by the trace of `ρ P(B)` with a
nonnegativity proof and lossless transport through `Complex.selfAdjointEquiv`.
`QuantumTheory.POVM.Discrete` defines `bornPMF` for countable outcome types with measurable
singletons. The diagonal spectral formulas are representations of the Born probability,
not its definition. Local compiled audits can inspect these bridges; the source CI does not
freeze their definition bodies or impose a `.re` token rule.

## Entropy

`QuantumTheory.vonNeumannEntropy` is `ENNReal`-valued so genuine divergence can be represented without
a junk finite value. `entropyOp ρ = -ρ log ρ` is defined through continuous functional calculus. In
finite dimensions entropy is automatically finite and the finite formulas are feature-owned
specializations of the same state model.

## Gibbs states and free energy

Scalar Gibbs inequalities, summable-family entropy comparison, and their equality conditions belong to
Math/Analysis/Inequalities/Gibbs.lean under Real. Bounded operator free-energy results and
countable probability-distribution variational and uniqueness results use this mathematical owner directly.
Normalization, positive comparison weights, and energy summability remain explicit hypotheses.
Equality forces saturation of the comparison mass and logarithmic bounds; zero probabilities are
allowed in the hypotheses. Operator-specific Peierls equality and spectral completeness remain downstream.


For a bounded self-adjoint Hamiltonian `hamiltonian`, `gibbsOp hamiltonian β` is defined by continuous functional
calculus as `exp (-β hamiltonian)`. The public bounded `gibbsState` API assumes finite dimensionality
directly; compactness, spectral summability, and strictly positive trace are derived internally.

`Gibbs/Boltzmann.lean` owns real energy-level weights, probabilities, mean energy, and the
Shannon entropy sum independently of Hilbert spaces; `Gibbs/Eigenbasis.lean` constructs density
operators from those scalar data on a nonempty basis with explicit Boltzmann summability.
There is no countability typeclass hypothesis on the index; positive summable Boltzmann weights
nevertheless force their support (here the full basis) to be at most countable.
It also owns transport between energy bases with the same energy labels: a bounded map carrying
one basis to the other intertwines the Gibbs density operators, and a linear isometry equivalence
preserves expectations when observables are pulled back by its inverse. Statistics-specific Fock
layers supply the basis correspondence and isometry; the Gibbs layer does not construct them.
`Gibbs/HeatOperator.lean` identifies this state with `gibbsState` when the basis diagonalizes
the bounded Hamiltonian, and identifies the spectral trace of its heat operator with the
partition sum. Bounded Gibbs entropy uses this equality and the canonical identity in
`Gibbs/EigenbasisEntropy.lean`. Eigenvector action of the bounded state belongs to
`Gibbs/State.lean`, independently of entropy.
`Gibbs/DistributionVariational.lean` proves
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
`measurementExpectation_eq_real_expectation` theorem gives the analytic real trace expectation;
pure-point energy series require their stated summability hypotheses. Source CI protects the
import boundaries, while mathematical ownership and scope are assessed from the Lean statements.

## Finite-dimensional specialization

Finite-dimensional code uses the same `DensityOperator` type. `DensityOperator/Finite.lean` and
`Entropy/Finite.lean` provide the ordinary trace and finite-sum specializations. There is no parallel
finite-dimensional state or measurement hierarchy.

The guiding rule is:

```text
dimension-independent state/expectation semantics
                ↓
summability-controlled spectral/diagonal foundation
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
