# Quantum density-state architecture

States, expectation values and measurement probabilities use one density
operator type on any complex Hilbert space. Finite-dimensional formulas
specialize that type.

## Physical postulate boundary

[`QuantumTheory/Postulates.lean`](../../LeanCondensedMatter/QuantumTheory/Postulates.lean)
is the boundary between general operator mathematics and its physical interpretation
in this project. It specifies the admissible states (`DensityOperator`), bounded
observables (`Observable`), Born event probabilities (`bornProbability`), and
closed-system unitary state updates (`DensityOperator.unitaryConjugate`).
Keep these primitive choices together as the minimal bounded quantum theory,
upstream of feature-specific results and representations.

These are physical inputs encoded by Lean structures and definitions, not new
Lean `axiom` declarations. Lean checks the nonnegativity of Born probabilities
and preservation of positivity, trace-class membership, and trace one under
unitary conjugation; it does not establish the physical validity of either rule.
The density, measurement, and dynamics packages develop mathematical consequences
of these inputs. This boundary does not specify measurement-induced state updates,
composite systems, or the dynamics of unbounded observables.

## Canonical state model

A [`QuantumTheory.DensityOperator`](../../LeanCondensedMatter/QuantumTheory/Postulates.lean)
contains a positive trace-class operator with trace one. Compactness,
self-adjointness and spectral summability follow. A unit vector on Mathlib's
sphere represents a pure state via its rank-one density. The
[purity criterion](../roadmaps/quantum-theory-foundations.md#pure-states-and-maximal-purity)
holds without a finite-dimensional assumption.

Canonical ownership is feature-based:

- `QuantumTheory/Postulates.lean` owns the physical postulate boundary described above;
  it imports only mathematical foundations;
- `QuantumTheory/DensityOperator/` owns derived density-state properties, rank-one projectors, expectation, purity predicates and formulas,
  diagonal formulas, and finite-dimensional specializations;
- `Math/OperatorTheory/Spectral/` owns scalar spectral measures, cyclic L² integration, and spectral
  projection identities for bounded self-adjoint operators, independently of quantum states;
- `Math/OperatorTheory/POVM/` owns general positive and projection-valued measures, discrete constructors,
  and first-moment representations;
- `QuantumTheory/POVM/` owns Born measures and state-dependent measurement expectations;
- [`QuantumTheory/Entropy.lean`](../../LeanCondensedMatter/QuantumTheory/Entropy.lean) owns von Neumann entropy and its diagonal/finite specializations;
- `QuantumTheory/Gibbs/` owns bounded Gibbs states, energy and free-energy results, entropy,
  equality/minimizer uniqueness, diagonal formulas, and pure-point Gibbs constructions.

The `QuantumTheory.POVM` umbrella exposes the mathematical POVM API, Born
measures, discrete distributions and bounded spectral resolutions.
`QuantumTheory.DensityOperator` re-exports it. Import the declaration-owning
leaves when implementing a theorem.

`Math/Analysis/InfiniteSum/Normalization.lean` owns `Real.normalizedWeight` and its scalar
summability, normalization and nonnegativity laws. Normalization requires a summable family
with nonzero sum. Diagonal density construction requires nonnegative weights, summability
and a positive sum. For Gibbs states on a nonempty basis, positivity follows from convergence
of the strictly positive Boltzmann series.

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

For a positive trace-class state `ρ` of trace one and any bounded operator
`A`, [`DensityOperator.expectation`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Expectation.lean)
is `Tr(ρ A)`. It is real on self-adjoint operators.

This complex-linear functional is positive, sends `I` to one and satisfies
`|Tr(ρ A)| ≤ ‖A‖`.

`DensityOperator.hasSum_expectation_term` gives the spectral expansion,
not the definition. For an observable,
`DensityOperator.expectation_isSelfAdjoint_of_isSymmetric` allows lossless
conversion to a real number via `Complex.selfAdjointEquiv`.
In finite dimension, [`DensityOperator.expectation_eq_linearMap_trace`](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Finite.lean)
recovers the ordinary trace.

### Arbitrary-index diagonal foundation

In a [Hilbert eigenbasis](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Diagonal.lean)
of `ρ` with weights `wᵢ`, any bounded `A` has expectation
`∑ᵢ wᵢ ⟨eᵢ,A eᵢ⟩`. The series converges absolutely. The set of indices with
nonzero weights is at most countable; the basis need not be. If `A` is an observable with
eigenvalues `Eᵢ` in the same basis, the sum is `∑ᵢ wᵢ Eᵢ`.

## Identifying measurements

`POVM.ext_effect` compares measurable events; `POVM.ext` recovers the same
operators from the scalar vector measures by Mathlib's complex polarization
identity `ext_inner_map`. In the [Born API](../../LeanCondensedMatter/QuantumTheory/POVM/Measure.lean),
`povm_eq_of_bornMeasure_pure_eq` needs only the distributions on unit vectors,
not equality on all mixed inputs. This identifies a measurement, not its
post-measurement state update or an unknown input state.

## Discrete measurements

[`POVM.ofEffects`](../../LeanCondensedMatter/Math/OperatorTheory/POVM/DiscreteMeasure.lean)
constructs a POVM from a strongly normalized positive family on any measurable
outcome space. Countability enters only for the probability mass function:

- `bornProbability P ρ B hB : NNReal` as the probability of a measurable event, including measurable singletons;
- `bornPMF P ρ : PMF M` as the normalized countable family.

`bornProbability` is defined in `QuantumTheory.Postulates` by the trace of `ρ P(B)` with a
nonnegativity proof and lossless transport through `Complex.selfAdjointEquiv`.
`QuantumTheory.POVM.Discrete` defines `bornPMF` for countable outcome types with measurable
singletons. General outcome distributions use `bornMeasure`, not an enumeration.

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
calculus as `exp (-β hamiltonian)`. The public bounded `gibbsState` API assumes a nonzero finite-dimensional
space; compactness, spectral summability, and strictly positive trace are derived internally.

For real `β`, `map_gibbsOp` transports the heat operator along a continuous unital ring
homomorphism carrying one bounded Hamiltonian to another. This works even between
different Hilbert spaces. For an antiunitary on a finite-dimensional space, the trace
is conjugated and the real partition function is preserved. On a nonzero space
`conjugateOperator_gibbsState_op` therefore transports the normalized density, including
when time reversal changes an external control parameter. No condition on the square of
the antiunitary or the multiplicity of the energy levels is needed.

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
Gibbs free-energy minimality and uniqueness for normalized energy-level distributions with
finite absolute mean energy and finite Shannon entropy. The real Helmholtz functional
requires both series to converge even when the partition function diverges.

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
`Entropy.lean` provide the ordinary trace and finite-sum specializations. There is no parallel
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

In `quantumStateResponseManyBodyThermal`, an arrow means that the layer on
the right may use the layer on the left:

```text
DensityOperator → Entropy → Gibbs → LinearResponse → SecondQuantization.Common.Thermal
DensityOperator → Dynamics → LinearResponse
DensityOperator → POVM → Gibbs
POVM → LinearResponse
```

In particular, density implementations must not depend on measurements
or thermal physics. The public `QuantumTheory.DensityOperator` umbrella
re-exports `QuantumTheory.POVM`; the graph checks the implementation
directories, not those two umbrellas.

The optional `scripts/CheckSemanticBoundaries.lean` and
`scripts/CheckArchitecture.lean` inspect elaborated declarations.
The source audit alone cannot establish unique ownership, definition bodies
or dimension independence.

## Scope boundaries

The current API does not yet provide a projective/ray pure-state presentation, unbounded operator-valued spectral resolutions, a full Schatten-ideal hierarchy, unbounded observables in the
bounded core, or thermodynamic limits. An
explicit one-dimensional-range predicate for pure density operators is likewise unnecessary for the
current maximal-purity characterization and should be introduced only if it becomes a useful public
formulation. These extensions should build on the canonical state and expectation APIs rather than
introduce parallel public state types.
