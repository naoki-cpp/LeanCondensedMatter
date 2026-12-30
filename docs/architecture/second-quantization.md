# Second-quantization architecture

This note records the stable ownership and dependency boundaries of
`LeanCondensedMatter/SecondQuantization/`. Lean declarations and the durable architecture audits under
`scripts/` are the source of truth; this document explains the intended shape of those checks.

## Ownership

### Modes, insertions and fields

A `Common.LadderLabel Mode` selects creation or annihilation in a single mode.
The pair `(τ, label)` records an operator insertion in imaginary time. Its time
is independent of the position of the external leg in a Wick diagram.
For `K = H − μN`, a creation insertion at τ acquires a factor exp(μτ)
when converting from K evolution to H evolution. An annihilation insertion
acquires exp(−μτ). Equal-time number-conserving products therefore carry
unit factor. Charge neutrality alone does not cancel factors at distinct times.

The basis-independent creation and annihilation maps on one-particle vectors
and smeared fields retain the field terminology. An applied electric field
in a response calculation is a separate physical quantity.

### Exchange relations and representations

`Common.ExchangeAlgebra s Mode A` bundles a choice of ladder operators in a complex
algebra `A`. Both occupation representations take `A` to be `Module.End ℂ` of their
algebraic Fock space. Pass the family explicitly so that distinct choices can coexist
in the same algebra.

`Common.ladderProduct` evaluates an ordered list of ladder labels in a monoid. `Common.ladderInteractionOn`
also needs finite sums and complex scalar multiplication. These operations work in
Mathlib's `TensorAlgebra ℂ V` before imposing exchange relations. Applying
`TensorAlgebra.lift ℂ f` evaluates the interaction by replacing each generator
`TensorAlgebra.ι ℂ v` with `f v` in the same order.

### Current linear-response interface

The shared theory in `QuantumTheory.LinearResponse` takes a one-parameter unitary group,
a continuous linear functional, and bounded measured/source operators. It imposes
neither H = dΓ(h) nor an equilibrium state. An interacting reference system can use this
interface when it supplies the required dynamics, state realization, and analytic hypotheses;
this is not a construction of arbitrary interacting Fock dynamics.

`Dynamics.Free` constructs the group from a bounded self-adjoint Hamiltonian and positive ℏ.
The generic group interface also accepts the existing Stone evolution for an unbounded
self-adjoint generator. It still acts on bounded observables: allowing an unbounded reference
generator does not make the measured observable, current, or perturbation unbounded.
The Stone generator must incorporate the chosen physical time scaling explicitly.

Response formulas accept continuous complex-linear functionals. Density operators provide normalized expectations.
`Response.Channel` stores bounded measured, source, and explicit observable-variation operators,
so contact contributions are part of the response data rather than silently omitted.
`Perturbation.TimeDependent` derives the interaction-picture response from bounded perturbations;
continuity, interval integrability, and norm bounds are explicit where required. In particular,
strong continuity of a reference group alone is not a proof of operator-norm continuity for
observable orbits, or of all scalar response integrability conditions.

Fermionic and bosonic layers supply their representations and statistics-specific results;
`Models` supplies concrete Hamiltonians, states, and currents. For the isometric one-electron embedding
`j`, `Fermionic.Transport.OneParticleResponse` requires `H j = j h` and matching ℏ for the
two-time response. The measured and source operators are one-body lifts. Any normalized
one-electron vector suffices for the kernel. The stationary conductivity formula uses an
occupied eigenvector and positive broadening. A density interaction with `V i i = 0` for
every mode annihilates this sector, so it can be added to `dΓ(h)` without changing the
one-electron response. The full-space Heisenberg identity in
`Fermionic.Transport.QuadraticResponse` still assumes `H = dΓ(h)`.

Mathlib's `SemiconjBy.exp_right` works within one algebra. The embedding here connects
different Hilbert spaces. [`freePropagator_apply_intertwine`](../../LeanCondensedMatter/QuantumTheory/Dynamics/EquationsOfMotion.lean)
therefore applies uniqueness for the linear Schrödinger equation to the two evolutions
of the same embedded vector.

For any finite-mode fermionic Fock density operator `ρ`, the
[one-body density matrix](../../LeanCondensedMatter/SecondQuantization/Fermionic/Algebra/OneBodyDensity.lean)
has entries `γᵢⱼ = ⟨cⱼ† cᵢ⟩ρ`. The [Gram matrix of operator expectations](../../LeanCondensedMatter/QuantumTheory/DensityOperator/Gram.lean)
is positive semidefinite for any family of bounded operators. For annihilators
it equals `γᵀ`, and for creators the CAR give `I − γ`. This proves the Pauli
bounds `0 ≤ γ ≤ I` in Mathlib's `MatrixOrder` (Löwner order).
The Hermitian matrix `γ` satisfies
`⟨dΓ(A)⟩ρ = tr(Aγ)` in the chosen coordinates. Taking `A = I` gives
`tr γ = ⟨N⟩ρ`, so `γ` is an ordinary matrix whose trace can differ from one.
These identities use all occupation sectors and require no Hamiltonian.
Mathlib provides `LinearMap.toMatrix` for the coordinates of `A` and
`Matrix.trace_single_mul` to recover individual entries. Using these,
`oneBodyDensityMatrix_eq_diagonal_iff` shows that `γ = diag(n)` is equivalent
to the diagonal mean formula for every one-body observable. The quadratic response uses this condition for both the commutator
and the explicit contact.

In a finite Fock energy eigenbasis with probabilities `pₘ`, the
[spectral weights](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/SpectralWeight.lean)
are `Wₘₙ = (pₘ + pₙ) v v†` with `vᵢ = ⟨m|cᵢ|n⟩`. Mathlib's
`Matrix.posSemidef_vecMulVec_self_star` gives positivity. The two ordered
products in `eigenbasisExpectation_mul_eq_tsum` sum to the CAR, hence `∑ Wₘₙ = I`.
For Gibbs probabilities, `fβ(Eₙ − Eₘ)(pₘ + pₙ) = pₙ` selects the occupied
part and gives `γ = ∑ fβ(Eₙ − Eₘ) Wₘₙ`, including all off-diagonal entries.
The eigenvalues here are many-body energies of the Gibbs generator, including
the chemical potential when it is `H − μN`.

Unbounded measured observables, currents, and perturbations remain outside this bounded-operator
Dyson interface. For an unbounded physical reference Hamiltonian, identifying the full perturbed
Schrödinger evolution with H₀ + λV(t) also needs domain and evolution arguments beyond the
interaction-picture construction. See the [quantum-theory foundations roadmap](../roadmaps/quantum-theory-foundations.md#bounded-one-particle-dynamics)
for the current group-based response scope and its remaining conditions.

Implementation anchors:

- [reference group and bounded Hamiltonian realization](../../LeanCondensedMatter/QuantumTheory/Dynamics/Free.lean);
- [bounded response channel](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Response/Channel.lean);
- [bounded time-dependent perturbation](../../LeanCondensedMatter/QuantumTheory/LinearResponse/Perturbation/TimeDependent.lean);
- [finite-Fock one-electron reduction](../../LeanCondensedMatter/SecondQuantization/Fermionic/Transport/OneParticleResponse.lean).

Second-quantization declarations are owned by exactly one of three statistics layers:

```text
SecondQuantization.Common
SecondQuantization.Fermionic
SecondQuantization.Bosonic
```

Files under `SecondQuantization/Common/` own statistics-independent constructions that still depend
on second-quantized semantics: occupation/Fock infrastructure, imaginary-time and thermal interfaces,
finite operator integration, diagram data, component decompositions, shuffles, and other reusable
many-body constructions.

Files under `Fermionic/` and `Bosonic/` own statistics-specific algebra, signs, occupation rules,
Hamiltonians, convergence assumptions, physical specializations, and final physics-facing theorems.
A declaration should not remain in a statistics-specific layer merely because that is where its proof
was first developed.

`Math.OperatorAlgebra.FiniteTrace` owns ordinary finite-dimensional operator trace, including
the algebraic free-module diagonal formula. Its bounded-operator adjoint law retains the
inner-product-space assumption. `Common.Thermal.FiniteGibbsCoordinate` identifies the finite
occupation trace ratio with the Gibbs expectation; no infinite-volume trace is inferred.

`QuantumTheory.Dynamics.Peierls` owns the statistics-independent signed Peierls phase,
its scalar derivative, and the one-particle hopping, link current, and contact operators.
The phase declarations retain their `QuantumTheory.PeierlsPhase` namespace.
Fermionic bounded and Fock realizations remain downstream.

The algebraic one-particle space, matrix units, bond operators and finite-incident
continuity identity are ordinary free-module linear algebra in `Math.LinearAlgebra.Finsupp`.
`Math.Geometry.SiteCoordinates` supplies only the coordinate-dependent position operator. The paired site/internal
index and algebraic one-particle spin-1/2 observables are owned by `QuantumMechanics.SingleParticle.SpinfulModes`.
Fermionic
`dGamma` Hamiltonians, charge densities, and bond currents remain in `Fermionic.Lattice`.

Particle-statistics-independent site geometry and bond coordinates are owned by `Math.Geometry.SiteCoordinates`, independently of one-particle hopping operators; bounded current/contact aggregation over a fermionic Fock representation remains in `Fermionic.Lattice`.

Particle-statistics-independent one-body current semantics are not second-quantization declarations.
They live upstream under `Math` and `QuantumTheory.Dynamics.ConservationLaw`; second-quantized layers only
supply `dGamma`, bounded-realization, lattice, and response adapters where those are genuinely needed.

## Repository-level dependency direction

The stable repository-level direction is

```text
Math, QuantumTheory
          ↓
SecondQuantization.Common
          ↓
SecondQuantization.Fermionic, SecondQuantization.Bosonic
```

The durable CI rules are current-state dependency rules:

- `Math` and `QuantumTheory` do not import `SecondQuantization`;
- `SecondQuantization.Common` does not import `Fermionic` or `Bosonic`;
- statistics-specific layers may consume Common and upstream reusable mathematics/quantum theory.

## Fermionic responsibility DAG

Within the fermionic tree, reusable theory flows downstream through explicit responsibility layers:

```text
Fermionic.Algebra
      ↓
Fermionic.Lattice              lattice realization
        ↓
Fermionic.Transport             bounded/Kubo specializations
        ↓
Fermionic.Validation            terminal examples and checks
```

Reusable `Algebra` does not depend on lattice realizations or downstream consumers.
`Lattice` does not depend on `Transport` or `Validation`, and `Transport` does not depend on
`Validation`. Basis-independent density families are ordinary compositions with `dGammaLinear`.

The `fermionicResponsibility` scoped DAG is defined in
`scripts/architecture/second_quantization.json` and checked by
`scripts/check_architecture_graphs.py`. Focused AlgebraicFock and Lattice rules
add domain-specific constraints without duplicating this graph.

## Public import hierarchy

The umbrella imports in `SecondQuantization.lean`, `Common.lean`,
`Fermionic.lean`, and `Bosonic.lean` define the public routes. A named subtree
is not necessarily an umbrella module: some paths are imported as leaves.

```text
SecondQuantization
├── Common
│   ├── Algebra
│   ├── CompletedSpace
│   ├── ImaginaryTime
│   ├── Perturbation
│   └── Thermal
├── Fermionic
│   ├── Algebra
│   ├── CompletedSpace
│   ├── Diagrammatics
│   ├── ImaginaryTime
│   ├── Lattice
│   ├── Thermal
│   ├── Transport
│   └── Validation
└── Bosonic
    ├── Algebra
    ├── CompletedSpace
    ├── Diagrammatics
    ├── ImaginaryTime.FreeEvolution (leaf)
    ├── Perturbation
    └── Thermal
```

`Bosonic.ImaginaryTime.FreeEvolution` has no intermediate umbrella. There is no
`Fermionic.Perturbation` umbrella; its perturbative endpoints are available
through the diagrammatics modules and the shared Common layer.

The full public entry point is

```lean
import LeanCondensedMatter.SecondQuantization
```

A development may stop at any reusable subtree boundary, for example

```lean
import LeanCondensedMatter.SecondQuantization.Common
import LeanCondensedMatter.SecondQuantization.Fermionic
import LeanCondensedMatter.SecondQuantization.Common.Perturbation
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport
```

Public consumers can choose the existing narrower
`Math.Combinatorics.PerfectPairing.VertexDiagram`,
`SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion`, or
`SecondQuantization.Fermionic.Diagrammatics.LinkedCluster` package instead of
the complete `Fermionic.Diagrammatics` tree. These existing branches are
semantically different, so adding another aggregate entry solely to decrease
source import counts would duplicate the public API.

The import graph exporter can compare the number of *distinct reachable
project-local modules* and the sum of their direct external-import edges
between each focused package and the complete umbrella. These are static
dependency-breadth proxies, not benchmarks for Lean build time, memory, or
Mathlib's transitive import graph.

Implementation modules should still import the narrowest leaf modules they use; umbrellas are public
package boundaries and navigation surfaces, not a reason to widen internal dependencies.
For example, `Fermionic.Diagrammatics.LinkedCluster.Theorem` uses the normalized
Dyson moment identity directly from `Fermionic.Diagrammatics.DysonDiagramExpansion`,
without importing the `Fermionic.Diagrammatics` umbrella.
The read-only `--report-umbrella-consumers` mode of
`scripts/export_module_import_graph.py` lists potential implementation-to-public-package
imports for manual review; it is not a prohibition on intentional public imports. When a file
sharing a directory name is itself a semantic base imported by descendants, it remains that base
rather than being turned into an aggregator that would create an import cycle.

`SecondQuantization.Common.Thermal` exports the generic Gibbs state from
`QuantumTheory.Gibbs.Eigenbasis`. For completed Fock space, use
`eigenbasisGibbsDensityOperator` with `Common.completedHilbertBasis` from
`SecondQuantization.Common.CompletedSpace.Basic`. The state's `expectation`
acts on bounded operators. For finite nonempty configurations, `Common.finiteGibbsExpectation`
in `SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge` is a complex linear map
on algebraic endomorphisms. Use it directly for both evaluation and linearity.
`SecondQuantization.Common.Thermal.FiniteCompletedGibbsCompatibility` identifies
the two expectations for operators that agree on the algebraic core.
`SecondQuantization.Common.Thermal.PartitionFunction` supplies both ensembles'
scalar sums to `GrandCanonicalSectorDecomposition`. Neither module imports the
full-Fock Gibbs density in `SecondQuantization.Common.Thermal.GrandCanonical`.
A future genuinely narrower public thermal package should be driven by
a documented consumer need, not by an import-count target.

One-body generalized current work that does not use second quantization should instead import the
appropriate `Math` leaf or `QuantumTheory.Dynamics.ConservationLaw` module.

Leaf implementation files are not a compatibility surface. A routing module without reusable
semantics should be removed in favor of the canonical declaration owner.

## Diagrammatics boundary

```text
Math.Combinatorics / Math.Analysis
  finite partitions, pairings, stable event and leg orders, and simplex factorization
          ↓
SecondQuantization.Common.ImaginaryTime / Common.Perturbation
  timed insertions and vacuum Dyson amplitudes
          ↓
SecondQuantization.Fermionic.Diagrammatics / Bosonic.Diagrammatics
  thermal amplitudes, Dyson coefficients, and connected theorems
```

### Diagram data and time order

`Combinatorics.VertexDiagram.Data` stores labels and one pairing on the dependent sum of
the vertices' legs. `VertexDiagram` lets each label determine the vertex arity.
`VertexDiagram.EvenBlocks r` uses separate labels for `2 * E` one-legged
external vertices and interaction vertices of valence `2 * r`. Wick amplitudes are
generic in `r`; quartic interactions take `r = 2`, and the two-point series takes `E = 1`. The subset moment and connected diagram
series are defined as zero on odd subsets. In contrast, the contribution of a partition
with an odd block vanishes by proof: no vacuum-free diagram has that partition.
The fixed flattened order is external-first, then increasing ambient interaction slots and
local indices. Its pairing is transported from the intrinsic one. `VertexDiagram.EvenBlocks` owns
slot relabeling and increasing standardization, using the finite-slot equivalences in
`Math.Combinatorics.Shuffle.SlotShuffle`.

- [StableEvents](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEvents.lean)
  sorts `Fin m ⊕ Fin n` by descending timestamp in any linearly ordered type, using
  ascending left-first rank at ties. It requires no parity, leg count, operator algebra,
  or expectation.
- [LegOrder](../../LeanCondensedMatter/Math/Combinatorics/Order/LegOrder.lean)
  expands that order into singleton source legs and even-width interaction blocks for any
  linearly ordered timestamp type. Fixed and time-sorted positions use the same
  lexicographic block enumeration with different event orders.
  `FamilySlotShuffleTo.ofBlockOrder` and `FiniteIndex.singletonBlockSigmaEquiv` retain
  local leg indices, discarding only the singleton index. By `legOrderPerm_sign` only
  source inversions contribute to `Fermionic.sourceOrderSign`: interaction blocks have even
  width.
- [OrderedInsertions](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/OrderedInsertions.lean)
  attaches real imaginary times and ladder labels to these positions via `legInsertion`
  and `timeOrderedInsertions`.
- [StableEventProduct](../../LeanCondensedMatter/Math/Combinatorics/Order/StableEventProduct.lean)
  reads the stable event order as a multilinear product without assuming commutativity.
  [EventCut](../../LeanCondensedMatter/Math/Analysis/OrderedSimplex/EventCut.lean) splits the product on a strictly decreasing chamber
  into three interaction segments; an interaction tied with a cut goes after the corresponding
  external event.

[MixedTimePairing](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/MixedTimePairing.lean) transports both endpoints
between fixed and mixed-time leg orders over any linearly ordered timestamp type.
[Components](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/MixedTimePairing/Components.lean) restricts this transport
to connected components and factors the relative permutation sign.
Injective interaction times guarantee equality of mixed-time pairings after any
slot relabeling. With ties, the relabeling can change their order; in general the
pairing must be transported along the induced permutation of leg positions.
Mixed-order fibers are Borel, including at ties. Fixing an order gives a continuous
integrand branch whose contractions still use the actual times.

The binary `Common.symmetricTimeOrderedProduct` averages a tie as `½(AB + ζ BA)`.
For homogeneous fermionic operators `ζ = (−1)^(p(A)p(B))`, so bilinears use `+1`
without a commutation assumption. `Common.stableTimeOrderedProduct` keeps `AB` at a tie.
It differs from the symmetric product by `½[A,B]_ζ` there and agrees at distinct times.
The stable order used in the diagrams does not perform symmetric averaging.

### External support and connected components

In [VacuumDecomposition](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/VacuumDecomposition.lean),
an interaction vertex is externally supported exactly when it is reachable from an
external vertex in the vertex graph. [Mixed-order vacuum splitting](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/MixedTimePairing/Vacuum.lean)
preserves order within both sectors for any linearly ordered timestamps. The even widths
of the complementary vertices make the inter-sector inversion count even.
For the component quotient `q = G.connectedComponentMk`, the interaction support
`G.reachableSupport Sum.inl Sum.inr` is the preimage of the range of `q ∘ Sum.inl`
under `q ∘ Sum.inr`. An empty external family gives empty support. Paired legs have
reachable incident vertices, so a support split is partner-invariant without a valence assumption.
`G.componentPartitionAlong Sum.inl` pulls back full-graph reachability, retaining
paths through internal vertices. Its blocks correspond to the marked components of
the ambient graph; the complementary components are vacuum components. Mutual
external connectivity means the external partition is top, which has one block for
a nonempty external sector and no blocks for an empty sector. A vacuum-free diagram
can have several externally supported components. For any marking `f` that makes
`G.connectedComponentMk ∘ f` surjective, `Finpartition.fiberPartsEquivAlong` identifies
the full components with their preimages. External vertices use `f = Sum.inl`. For two external
legs, parity forces both into the same component.

In general, `Finpartition.fiberPartsEquivAlong` only requires that precomposition
preserve the range. The codomain may contain unused labels.
`Finpartition.extendPart` extends a partition's block projection to a sum type by
assigning the right summand to existing blocks. Its fibers group vertices by external block.
Agreement with the graph component partition requires matching both the external partition
and the external support of each internal vertex. This criterion is parity-independent
and excludes vacuum components without requiring all external vertices to be connected.
Component assembly uses this criterion to combine connected even-valence blocks of
prescribed even external sizes with an independent assignment of interaction slots.

Component restriction and assembly are owned by
`Math.Combinatorics.PerfectPairing.EvenBlockComponents`. They obtain the external
and interaction sectors using `Finset.toLeft` and `Combinatorics.rightSubtypeSector`.
`Finpartition.rightSubtypeSectorEquiv` decomposes the right sector for any finite partition,
not only a graph's connected components. Each component has an even external count
because its restricted pairing has even cardinality and the internal vertices contribute
an even number of legs each. `Finset.evenOrderIso` and the increasing inclusion of its flattened legs
define the same embedding used by `componentLegShuffle` and pairing restriction.
`PairingOn.vertexGraphRestrictAlongEquivIso` identifies the induced graph, including
isolated zero-leg vertices in generic vertex diagrams. Loops and parallel contractions
remain in the pairing. Both the external-only and full-leg shuffles use
`Finpartition.shuffleOfFibers`, allowing empty fibers.

The support split separates the pure-vacuum components into a `VertexDiagram` of the
same even valence on the complementary slots. `FiniteIndex.singletonBlockSplitEquiv`
provides the flattened leg coordinates of this subset/complement split. The vacuum-free
diagram keeps the original external labels. Mixed-time transport standardizes each component's interaction slots
and gives the relative permutation between fixed and mixed-time shuffles.
`PairingOn.normalizedPairSigmaEquiv` needs only partner preservation to identify the pairs;
monotonicity of the mixed shuffle on each component additionally preserves their endpoint order.

`PairingOn.IsBridgeFreeOn` is the mathematical cut predicate. Cutting a selected partner
pair does not cut the other contractions between those vertices.
The fermionic two-point 1PI sum applies this predicate only to internal lines and
excludes the zero-interaction bare line; these restrictions do not belong to the
vacuum-support split. The generic `PairingOn.preconnected_withoutPair_iff_marked_connected`
needs even leg counts at unmarked vertices, not quartic interactions. The sum retains its
external propagators: identifying it with a proper self-energy still requires an
amplitude-preserving 1PI decomposition, external-leg amputation, and a representation
matching `QuantumTheory.Transport.IsSelfEnergy`.

### Amplitudes and linked-cluster endpoints

`Common.Perturbation.VertexDysonAmplitude` owns scalar integration and component
factorization. `VertexDiagram.orderedDataPairingEvaluation` contracts ordered legs with a crossing weight.
`VertexDiagram.orderedVertexEvaluation_eq_prod_components` factors the evaluation over a commutative monoid.
`VertexDiagram.sum_orderedDataEquiv` counts vertex orders independently of the integral.
`VertexDiagram.orderedData_pow_crossingCount_eq_prod_components` allows arbitrary bosonic valences and requires
even fermionic valences. The integrated factorization additionally assumes
continuous vertex factors and measurable locally bounded ordered pairing evaluations.
Finite-family ordered-simplex factorization belongs to
`Math.Analysis.OrderedSimplex.FamilyShuffle` and additionally requires that the assembled
integrands agree with shuffled local products. Bosonic
`Diagrammatics.DysonDiagramExpansion.Pairing` uses the shared amplitude for its thermal
pairing expansion.

The fermionic `DysonDiagramExpansion.Amplitude` module supplies `WickDiagram`,
mixed-time Wick weights and single-diagram integrals for interaction vertices of width `2 * r`. The vertex Dyson weight `−g`
belongs to the interaction, not to an external insertion.
`DysonDiagramExpansion.Pairing` gives the fixed-time Wick expansion for an ordered sequence
of vertices with arbitrary widths and an even total number of legs.
`DysonDiagramExpansion.VertexCoefficients` orders external insertions and number-conserving
vertices of width `2 * r` stably, including ties. It accounts for the fermionic permutation
sign and keeps the chemical-potential factor of the physical fields explicit.
`DysonDiagramExpansion.Series` defines the formal source series and its vacuum-normalized form.

- `Finpartition.koszulSign` in `Math.Combinatorics.Shuffle.FinpartitionOrderShuffle` gives
  the regrouping sign over any ring. Even blocks make it independent of the block order.
  For separated even blocks the sign is one on every coarsening.
- `LinkedCluster.ComponentSign` and `LinkedCluster.ComponentFactorization` combine the
  external regrouping sign with the mixed-time crossing weights. The factorization uses
  order-preserving local embeddings but does not discard inter-component crossing parity.
  The fixed-time identity holds also at ties, and the integral sum uses the shared
  family shuffle with empty fibers allowed.
- [MixedTimePairing.Vacuum](../../LeanCondensedMatter/Math/Combinatorics/PerfectPairing/MixedTimePairing/Vacuum.lean) factors the pairing evaluation for any
  involutive exchange weight on a mixed-order support split. Even vacuum widths remove the relative
  sign. Only the normalized pairs need matching kernel values.
- `LinkedCluster.VacuumCancellation` factors supported and vacuum amplitudes for
  number-conserving vertices of width `2 * r` at all times. Only the vacuum factor uses zero-external pairing transport. On the strict
  interaction chamber it agrees with the ordered vacuum integrand. With `0 ≤ β`,
  the binary simplex integral identity gives the Cauchy product with the vacuum series.
  Dividing by the partition series normalized to constant term one cancels only pure
  vacuum components.
- `LinkedCluster.PartitionFactorization` uses even external partitions and connected
  component assemblies to express the remaining diagram series as a signed partition sum.
  `LinkedCluster.SourceCumulants` combines physical-H transport with vacuum cancellation
  and performs Koszul-signed inversion on selected external subsets for any real `μ`. The inversion
  assumes `0 ≤ β` only for even selected supports of size at least four. The empty
  subset has moment one and connected contribution zero.
- `Fermionic.Diagrammatics.TwoPoint` specializes the same even-width interaction series to two external
  fields. Partition normalization equals the connected two-point series for `0 ≤ β`;
  the formal two-external source cumulant equals that connected series for any `β`.
  This does not identify either formal series with an analytic Green function.

The formal and analytic finite-mode fermionic partition-function endpoints belong to
`Fermionic.Diagrammatics.LinkedCluster`. The statistics-independent algebraic bridge
compares `PowerSeries.egfCoeff Z S.card` with `Finpartition.momentFromCumulant κ S`.
Component factorization supplies this identity for the connected diagram sums `κ`.
The formal subset cumulants do not assert analytic source convergence or define an
analytic Grassmann-source functional. See the [linked-cluster roadmap](../roadmaps/linked-cluster-theorem.md)
and [completed theorem index](../completed.md) for the precise endpoints and hypotheses.

The [exterior multiplication law](../../LeanCondensedMatter/Math/LinearAlgebra/ExteriorAlgebra/SourceMonomials.lean)
uses the existing ordered Koszul sign for products over **all** partition
blocks; overlapping binary supports vanish. The
[physical exterior partition coefficient](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/ExteriorSourceMoments.lean)
is the vacuum-normalized Dyson moment, proved from the existing connected
diagram partition expansion. It keeps the same inverse-temperature condition,
including no sign condition for two external slots. The same coefficient is
obtained from the finite nilpotent exponential of the polynomial whose
coefficients are the connected diagrams. On all supports, the existing signed
triangular cumulants give that polynomial whenever `β ≥ 0` if there are at
least four ambient slots. The [finite nilpotent logarithm](../../LeanCondensedMatter/Math/RingTheory/PowerSeries/FiniteLog.lean)
recovers exactly that cumulant polynomial, with no change to the signed
triangular backend. Salmhofer §2.3, Eqs. (10)–(11), and Aretz–Salmhofer
Eqs. (2.6)–(2.7) order the creation-source derivatives forward and the
annihilation-source derivatives in reverse, with Aretz–Salmhofer normalizing
the generating function by `Z₀`. Here the basis records increasing external
slots, and crossing terms retain their Koszul signs. This is a comparison of
algebraic conventions, not an identification with a real-time functional;
the separate scalar replica and interaction-order logarithms are unchanged.

## Fermionic field/current boundary

The basis-independent algebraic field architecture is documented separately in
[`fermionic-field-operators.md`](fermionic-field-operators.md). The one-body/current boundary is

```text
Mathlib.Algebra.Lie.OfAssociative (`⁅A,B⁆`)
        ↓
Math.Analysis.ConservationLaw.FluxBalanceLaw
        ↓
QuantumTheory.Dynamics.ConservationLaw
        ↓
QuantumMechanics.SingleParticle
        ↓
Fermionic.Algebra / Fermionic.Lattice
        ↓
Fermionic.Transport
```

Basis-independent density constructions use `dGammaLinear` composed with the one-body observable
family directly. The general Lie-homomorphism balance applies to `dGammaLieHom` in the algebraic Fock layer.
It is not necessary to introduce a field-specific balance adapter. Generic response, resolvent,
conductivity, and Středa mathematics belongs upstream under `QuantumTheory` or other reusable owners;
`Fermionic.Transport` contains statistics/model-specific bounded adapters and physical current
response specializations.

Finite one-particle kernels lift through `AlgebraicFock.occupationDgamma`, the coordinate form of
`dGamma`. The usual `imaginaryTimeEvolve` acts on this time-independent operator.
In `Fermionic.ImaginaryTime.OperatorInsertion`, finite two- and four-leg observable expansions and
the disconnected two-observable subtraction take any complex-linear functional on algebraic-Fock
endomorphisms. Their proofs use linearity, not Gibbs, KMS, Wick factorization, or a fixed particle
number. The disconnected subtraction uses `connectedCorrelation`
directly rather than a one-use observable-specific definition. To interpret it as a physical
second cumulant, the functional must be normalized on the identity. Thermal or other
concrete state realizations remain separate.
`Fermionic.Thermal.GrandCanonicalFreeGreenFunction` gives one formula for both time orders, the
symmetric equal-time value and distinct modes. `Fermionic.Thermal.ParticleHoleBubble` uses the
four-point Bloch–de Dominicis theorem for free grand-canonical Gibbs states at strictly
ordered imaginary times. With `G = −⟨Tcc†⟩` the connected contraction is
`−Tr(A G(τ,τ') B G(τ',τ))`. [Chen and Zhang, supplement (S3)–(S6)](https://doi.org/10.1103/PhysRevLett.114.126602)
use `G_CZ = −i⟨Tcc†⟩ = iG` and `U = −⟨T J S⟩`. Compare only the connected part after
accounting for both conventions; the spatial current vertex is not derived here.
For positive imaginary-time difference, the diagonal free
propagators reduce the bubble to the one-particle transition sum with weight
`fᵢ (1-fⱼ) exp((εᵢ-εⱼ)τ)`. For any periodic bosonic frequency the regular
part of its Fourier integral is the complex-energy Lehmann sum with Fermi occupations,
by `fᵢ (1-fⱼ) (exp(β(εᵢ-εⱼ))-1) = fⱼ-fᵢ`. Only at zero frequency, the integral
also contains `β ∑_{εᵢ=εⱼ} Aᵢⱼ Bⱼᵢ fᵢ(1-fⱼ)`, including degenerate off-diagonal
matrix elements. This is the free connected bubble specialization of
[Watzenböck et al., Eqs. (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9).
The disconnected part has already been removed; the occupation weights are not
a normalized one-particle Gibbs state to which a second mean subtraction applies.
`SecondQuantization.Common.Thermal.Occupation` owns `thermalOccupation` and the
statistics-indexed `freeThermalPairValue`, with weights `f = 1/(exp(βξ)-ζ)` and
`1+ζf`. For finite fermionic modes, `grandCanonicalFiniteGibbsExpectation_pair`
identifies the two bare orderings with `f` and `1-f` on the diagonal.
`grandCanonicalContraction_eq_freeThermalPairValue` then attaches
the two physical-H field phases without changing the thermal occupation.
The bosonic Bloch–de Dominicis recursion uses the `.boson` specialization under its
existing positive-exponent and summability hypotheses. Differentiation away from the
zero denominator is also shared; the normalized Fermi derivative peak limit remains
fermionic. The Fourier calculation reuses the periodic exponential
integral in `LinearResponse.Lehmann.Matsubara`; it ignores equal-time endpoints only by
interval-integral congruence. The one-particle occupations are not normalized Gibbs
probabilities. This establishes the frequency response after evaluating the free bubble,
rather than an unevaluated infinite fermionic-frequency convolution as in Eq. (S7).
The charged-field phase shift cancels in the neutral bubble; the separate fermionic
Fourier representation, metallic RA-only approximation, and interacting response are
not established by this finite identity.
`Fermionic.Diagrammatics.LinkedCluster.GroupedSourceMoments` owns `weightedGroupedSourceCumulantSeries`
for arbitrary finite source-label families. `BilinearObservable` identifies its two-bilinear
specialization with the physical thermal trace. The partition sum retains precisely
the elementary partitions whose join with the observable grouping is top. This is the
[Leonov–Shiryaev selection criterion](../../LeanCondensedMatter/Math/Combinatorics/Cumulant/Product.lean),
not the stronger requirement of elementary connectedness. In the four-slot term it removes
the within-observable pair product and keeps the two crossed pair products with their
original Koszul signs. For any finite family of separated even source groups, the
[normalized grouped source-subset cumulant](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/GroupedSourceMoments.lean)
now discharges the signed refinement-factorization hypothesis: every coarsening has
outer sign one even if its own blocks interleave. The elementary shuffle signs remain
inside each coarse block. The two-bilinear Dyson response uses this ordinary grouped cumulant with the kernel weights. The general identity is for the normalized
subset series and does not identify arbitrary nonlocal or unequal-time groupings
with time-local composite operators.
For finite modes and `0 ≤ τ′ ≤ τ ≤ β`,
the same module identifies the free constant term and proves convergence to the
interacting correlation near zero coupling. The basis-coordinate insertion theorem accepts an
arbitrary one-particle linear map.

The generic bounded one-body response module does not assume a current-density convention.
The symmetrized velocity current `1/2 {v,m}` is a downstream realization, while corrected,
orbital, nonlocal, or otherwise model-specific currents can enter through the same arbitrary
one-body observable boundary.

## Algebraic Fock operator coordinates

The algebraic Fock spaces over a complex vector space are the symmetric algebra
for bosons and the exterior algebra for fermions. In each statistics namespace
`AlgebraicFock.occupationEquiv` takes occupation vectors to the algebra induced by
a chosen basis. The fermionic implementation orders the modes for exterior signs.

[The bosonic polynomial model](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/Polynomial.lean)
uses Mathlib's `SymmetricAlgebra.equivMvPolynomial` and `Module.Basis.unitsSMul`.
The occupation vector with counts `n` maps to the monomial with exponents `n`
divided by the product of the square roots of the factorials of its counts.
This sends the vacuum to one and realizes creation and annihilation as variable
multiplication and partial differentiation. Finite support suffices for arbitrary
mode sets. The basis supplies dual coordinates for differentiation. The algebraic
equivalence makes no assertion about Hilbert norms or unbounded operator domains.

`SecondQuantization.Common.Algebra.AlgebraicFock` owns the reusable occupation-basis coordinate API.
The scalar-generic support selection rule `Finsupp.CarriesShift` is owned by
`LinearAlgebra.Finsupp.SupportShift`; particle-number and energy shifts specialize it.
For fixed basis labels, `matrixCoeffLinear m n` is the canonical complex-linear functional on
algebraic-Fock endomorphisms; composition formulas belong there rather than in the trace layer.
The finite-support coordinate expansion belongs to `LinearAlgebra.Finsupp.Operator`, independent
of grading shifts. It uses Mathlib's `Finsupp.linearCombination_apply_of_mem_supported` with
`Finsupp.basisSingleOne`, the same basis used for extensionality.
`Finsupp.commute_of_single_smul` uses this basis to prove commutation from commuting index maps
and invariant weights. `Finsupp.localShiftAlgebra` closes shifts that read and update only a
specified set of sites under algebra operations. Disjoint sets give commuting algebras, so
Holstein–Primakoff spin polynomials commute across sites without a finite-site assumption.
Basis-diagonal operators are represented by the algebra homomorphism
`Finsupp.diagonalOperator : (Config → ℂ) →ₐ[ℂ] End`.

Imaginary-time diagonal evolution specializes that algebra representation. Its invertible form is
`diagonalEvolutionEquiv`, and operator Heisenberg evolution is the conjugation algebra equivalence
`(diagonalEvolutionEquiv energy τ).conjAlgEquiv ℂ`. Consumers should use the bundled `map_*`
interface rather than operation-specific forwarding lemmas. Time here has inverse-energy units:
the basis weights are exp(τ Eₙ). Imaginary times act by algebra automorphisms, with successive
conjugations adding their parameters. Conjugation preserves the support of each basis column
because exp(τ(Eₘ−Eₙ)) never vanishes. This does not assert support preservation for general
superpositions or boundedness on completed space.

For both CAR and CCR, `ExchangeAlgebra.carriesShift_ladderOperator` uses the diagonal
mode-number identity to obtain the shift `ΔE` recorded by `LadderLabel.energyShift`.
Creation adds `εᵢ` and annihilation subtracts it. The resulting conjugation law
`ExchangeAlgebra.heisenbergEvolve_ladderOperator` gives the factor `exp(τ ΔE)`.
`heisenbergEvolve_ladderProduct` accepts this single-operator law for any algebra
automorphism and adds the shifts while preserving the order of the factors.

This algebraic coordinate layer is dimension-independent. Ordinary `LinearMap.trace` is only used
for finite configuration types; possibly infinite occupation bases use `Finsupp.tsumTrace` together with
explicit summability hypotheses.

KMS trace rotation and the scalar-exchange peel live in
`Common/Thermal/BlochDeDominicis/GibbsTracePeel.lean`. Diagonal
evolution supplies the energy shift; the summable double series licenses the trace
interchange. The ratio identity additionally requires a nonzero exchange denominator.
It normalizes the whole peel before using linearity. For finite configurations
the indexed form follows by linearity, and the singleton tail gives the two-point formula.
Concrete bosonic contractions instead use ladder trace cyclicity and summability
of finite ordered products, not closure under all endomorphism products.

## Finite operator realizations

Finite-dimensional operator transport has two intentionally distinct canonical realizations. Analytic
Dyson and Bochner-integral code uses
`Common.finiteContinuousOperatorAlgEquiv`, which transports algebraic Fock endomorphisms to bounded
operators on `Config → ℂ`. Hilbert-space adjoints and density-operator expectations use
`Common.finiteHilbertOperatorAlgEquiv`, which transports to bounded operators on
`EuclideanSpace ℂ Config`.

Consumers use these bundled algebra equivalences directly, including their standard `map_*` laws.
Representation-specific semantic bridges remain at their owners: basis and coordinate formulas and
the operator-integral compatibility theorem on the analytic side, and basis, adjoint, and
self-adjointness criteria on the Hilbert side. The two realizations are not identified merely because
they are finite-dimensional.

## Thermal partition ownership

`Bosonic.Algebra.FreeHamiltonian` supplies the diagonal energies without imaginary-time
evolution or CCR. `Bosonic.Thermal.PartitionFunction` uses `Matrix.diagonal` for the finite-mode
inverse determinant. `Bosonic.Thermal.OccupationMoments` separates mode and total occupations.
The abstract exchange-weighted connected-cycle combinatorics stays in `Math.Combinatorics.Permutation.TraceLog`.

Particle-number ensembles and Bose/Fermi partition functions belong to `SecondQuantization`.
The fermionic finite-mode product and the bosonic convergent occupation-space partition function
remain in their statistics-specific thermal modules. Their analytic hypotheses must not be
inferred from formal permutation or power-series identities.

## Bosonic boundary

Bosonic results may reuse Common infrastructure, but finite-fermion trace arguments do not apply
merely because the bosonic mode type is finite: any **nonempty** finite bosonic mode type has an
infinite occupation basis (the empty mode type has only the vacuum). Completed operators require
explicit product domains, and free Gibbs expectations require summability and KMS hypotheses. Fixed-order Dyson identities do not supply all-order interacting convergence.

## Refactoring rule

Architecture cleanup should optimize for semantic ownership and API size, not theorem-name length.
Good deletion targets are dead declarations, one-use public wrappers, and modules that contain only a
proof-routing theorem whose proof can be absorbed by its sole consumer with a net code reduction.
Rename-only churn is not an architecture improvement by itself.

When a reusable concept survives, keep it at the narrowest authoritative owner. When only a proof path
survives, keep that path private/local rather than turning it into public API.

Permanent architecture CI should encode the current layer graph, canonical ownership, dimension
boundaries, and semantic safety rules. It should not accumulate a history of removed files, former
owners, or incidental proof syntax.

## CI-enforced invariants

`python3 scripts/check_architecture.py --scope all` is the blocking source-level
entry point. It runs the declarative graph and source-contract checks defined
in `scripts/check_architecture.py`:

- `scripts/check_architecture_graphs.py` reads the primary
  `scripts/architecture/second_quantization.json` graph and the scoped DAGs
  in `scripts/architecture/source_topology.json`;
- `scripts/check_source_contracts.py` checks selected canonical files,
  directories, required imports, and forbidden import paths.

The primary graph disallows reverse imports from `QuantumTheory` into
`SecondQuantization` and prevents `SecondQuantization.Common` from importing
the statistics-specific layers. The `quantumStateResponseManyBodyThermal` scoped
graph further enforces source-module dependency direction between generic
density states, Gibbs/entropy, linear response, and Common thermal consumers.
It does not assert that `SecondQuantization.Common.Thermal` owns density-state
or linear-response definitions.

These source audits do not establish declaration ownership or type-level
dimension independence. Use the local elaborated-environment audits
`scripts/CheckSemanticBoundaries.lean` and `scripts/CheckArchitecture.lean`
for those focused questions; ordinary Lean declarations and proofs remain
authoritative. A history of retired paths or proof shapes does not belong in
permanent architecture CI.
