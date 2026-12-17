# Second-quantization architecture

This note records the stable ownership and dependency boundaries of
`LeanCondensedMatter/SecondQuantization/`. Lean declarations and the durable architecture audits under
`scripts/` are the source of truth; this document explains the intended shape of those checks.

## Ownership

### Current linear-response interface

The shared theory in `QuantumTheory.LinearResponse` takes a one-parameter unitary group,
a normalized continuous functional, and bounded measured/source operators. It imposes
neither H = dΓ(h) nor an equilibrium state. An interacting reference system can use this
interface when it supplies the required dynamics, state realization, and analytic hypotheses;
this is not a construction of arbitrary interacting Fock dynamics.

`Dynamics.Free` constructs the group from a bounded self-adjoint Hamiltonian and positive ℏ.
The generic group interface also accepts the existing Stone evolution for an unbounded
self-adjoint generator. It still acts on bounded observables: allowing an unbounded reference
generator does not make the measured observable, current, or perturbation unbounded.
The Stone generator must incorporate the chosen physical time scaling explicitly.

`Math.FunctionalAnalysis.NormalizedFunctional` defines `NormalizedFunctional` as a continuous complex-linear functional
on a normed space with a distinguished unit with value one on the identity; positivity is not a field of this minimal
interface. `DensityOperator` realizations provide physical expectations separately.
`Response.Channel` stores bounded measured, source, and explicit observable-variation operators,
so contact contributions are part of the response data rather than silently omitted.
`Perturbation.TimeDependent` derives the interaction-picture response from bounded perturbations;
continuity, interval integrability, and norm bounds are explicit where required. In particular,
strong continuity of a reference group alone is not a proof of operator-norm continuity for
observable orbits, or of all scalar response integrability conditions.

Fermionic and bosonic layers supply their representations and statistics-specific results;
`Models` supplies concrete Hamiltonians, states, and currents. A many-body-to-one-particle
reduction is a separate result with its own hypotheses. For example,
`Fermionic.Transport.OneParticleResponse` proves a finite-Fock, one-electron stationary-state
reduction under a noninteracting second-quantized Hamiltonian; it is not a reduction theorem
for every interacting state or general thermal state.

Unbounded measured observables, currents, and perturbations remain outside this bounded-operator
Dyson interface. For an unbounded physical reference Hamiltonian, identifying the full perturbed
Schrödinger evolution with H₀ + λV(t) also needs domain and evolution arguments beyond the
interaction-picture construction. See the [quantum-theory foundations roadmap](../roadmaps/quantum-theory-foundations.md#bounded-one-particle-dynamics)
for the current group-based response scope and its remaining conditions.

Implementation anchors:

- [reference group and bounded Hamiltonian realization](../../LeanCondensedMatter/QuantumTheory/Dynamics/Free.lean);
- [normalized functional](../../LeanCondensedMatter/Math/FunctionalAnalysis/NormalizedFunctional.lean);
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

Ordinary finite-dimensional operator trace is owned by `Math.OperatorAlgebra.FiniteTrace`
for normed spaces; its adjoint law retains the inner-product-space assumption. Common's
finite analytic Fock adapter owns the occupation-basis formula and algebraic-trace transport,
while the analytic Dyson partition function uses this mathematical trace directly.

The statistics-independent signed complex Peierls phase and its scalar derivative are owned by
`QuantumTheory.Dynamics.PeierlsPhase`. One-particle Peierls hopping, link current, and contact operators
with their algebraic source derivatives are owned by `QuantumTheory.Dynamics.Peierls`;
these statistics-independent building blocks are shared upstream of both single-particle
mechanics and second quantization. Fermionic bounded/Fock transports remain downstream.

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
│   ├── Diagrammatics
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
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics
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
Dyson moment identity from `Fermionic.Diagrammatics.DysonDiagramExpansion.Reindexing`;
it imports this owner directly rather than the broader
`Fermionic.Diagrammatics.DysonDiagramExpansion` package umbrella.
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

The current diagrammatic architecture separates reusable combinatorics from statistics-specific
amplitudes.

```text
Math.Combinatorics
  finite partitions / pairings / cumulants
          ↓
SecondQuantization.Common.Diagrammatics
  ordered data / components / reassembly / shuffles / simplex products
          ↓
SecondQuantization.Fermionic.Diagrammatics
  fermionic pair values / signs / Wick amplitudes / Dyson expansions
          ↓
physics-facing connected theorems
```

Common owns component and shuffle structure when no fermionic sign or energy data is required.
Canonical increasing enumeration of finite slot sets belongs to
`Math.Combinatorics.Shuffle.SlotShuffle`. Two-point and external-insertion standardization both
use these equivalences while retaining their separate leg and pairing representations.
Finite-partition sums of ordered-simplex integrals are owned by
`Math.Analysis.OrderedSimplex.FamilyShuffle`. Its factorization theorem requires local
measurable boundedness and equality of assembled integrands with shuffled local products.
`Common.Diagrammatics.VertexDysonAmplitude` owns the integrated amplitude and its component
factorization for label-dependent even leg counts. The theorem assumes continuous vertex time
factors and measurable locally bounded ordered pairing evaluations. The fermionic and bosonic
realizations supply their own integrands; local-order-fixed external-insertion shuffle sums use
`FamilyShuffle` directly. `Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing` owns the concrete
bosonic thermal amplitude and Gibbs coefficient-to-pairing expansion, consuming the shared
amplitude directly.
Fermionic modules should call those results directly instead of exposing parameter-substitution or
proof-routing wrappers.

`Combinatorics.VertexDiagram.Data` stores a labelling and one pairing on the dependent
sum of the vertices' legs. `VertexDiagram` uses a common label type and lets each
label determine the arity. `Common.ExternalInsertionDiagram` instead takes two label
functions: one on `Fin (2 * E)` for single-leg insertions and one on the interaction
support for quartic vertices. Thus the type rules out wrong-sector labels. Two-point
diagrams have `E = 1`; odd external moments vanish separately by fermion parity.

The fixed order lists external slots first, then interaction slots in increasing
ambient order, each with local indices `0,1,2,3`. The flattened pairing is a transport,
not stored data. For mixed-time positions `FamilySlotShuffleTo.ofBlockOrder` uses
`VertexDiagram.orderedLegEquiv` to restore the vertex and local index. Both views
discard only the singleton leg index via `VertexDiagram.singletonBlockLegEquiv`.
Full time sequences use `Fin (2 * E) ⊕ (Fin n × Fin 4)` directly.

Support is reachability from an external vertex. Paired legs have reachable incident
vertices, so the pairing respects this split without any finiteness or valence assumption.
The supported interaction slots still form a subset of a given finite set of slots.
For finite graphs, `vacuumComponentParts` is the complement of `externallySupportedComponentParts`;
`Finset.prod_mul_prod_compl` factors commutative products of component weights.
`externalComponentPartition` pulls back full-graph reachability along `Sum.inl`, including
internal paths. Its blocks correspond to the supported components via
`supportedComponentsEquivExternalBlocks`.
Mutual external connectivity means the partition is top. The top partition has one block
for a nonempty external sector and no blocks for an empty sector.
`HasNoVacuumComponent` is independent: the partition omits purely internal components.
For two-point diagrams, parity places both external vertices in the same block.
Diagram families use `SimpleGraph.componentPartition` and `componentBlock` for full finite
vertex types, or `componentPartitionOn` and `componentBlockOn` for ambient-finset subtypes.

`PairingOn.IsBridgeFreeOn` owns the mathematical cut-connectivity predicate for any vertex
domain. It removes a selected *pair*, not the simple-graph edge representing potentially parallel
pairs. `ExternalInsertionDiagram.IsOneParticleIrreducible` in `ExternalInsertion.Core.Diagram`
specializes this predicate to the interaction sector and excludes the zero-interaction bare line.
The generic `PairingOn.preconnected_withoutPair_iff_marked_connected` theorem only requires even
leg counts at unmarked vertices, not quartic interactions or a fixed external arity. Marking the
external vertices yields the external-connectivity criterion, including two-point reachability.
General cut geometry belongs to `PairingOn.vertexGraphWithoutPair` and Mathlib's `SimpleGraph`
bridge and component APIs.
The fermionic integrated 1PI coefficients and formal series reuse the existing Wick-Dyson
amplitudes; these objects still carry their unamputated external propagators. Their identification
with the proper Dyson self-energy requires an amplitude-preserving decomposition into 1PI
insertions, external-leg amputation, and a frequency/operator representation matching
`QuantumTheory.Transport.IsSelfEnergy`. A general bridge-component decomposition of paired
vertex diagrams, followed by specialization to the two-external-vertex chain, is the natural
boundary for the outstanding combinatorial reconstruction. These further bridges are not
established here.


For an external-insertion component, Mathlib's `Finset.toLeft` is the canonical finite external
sector, while `interactionSector` extracts its ambient interaction vertices. External support is
exactly nonemptiness of `toLeft`. Every component carries an even number of external insertions,
proved from the fixed-point-free restricted pairing and the four-leg contribution of each
interaction vertex. Its local external sector is therefore indexed by
`Fin (2 * externalPairCount)`; `ExternalInsertionDiagram.externalSectorOrderIso` gives the
canonical increasing identification with the ambient external subset, preserving external insertion
order for later sign-sensitive constructions. `ExternalInsertionDiagram.restrictComponent`
combines that external-sector ordering with the extracted interaction sector and the
partner-invariant restricted pairing to produce a standalone external-insertion diagram for any
connected component.
`Common.Diagrammatics.ExternalInsertion.Components.SupportFiber` owns the external-support fiber equivalence, its complementary vertex/leg coordinates,
and finite sums. Restriction, inverse proofs, and the graph-sum isomorphism are internal to the fiber.
`Core.SlotCongr` owns vacuum-free and fixed-partition relabeling and increasing slot
standardization; `Pairing.MixedOrder` owns the corresponding mixed-pairing transport.
The fermionic amplitude factorization reindexes both sectors into their standalone mixed-time
positions. The vacuum factor is a zero-external Wick diagram; the ordered vacuum integrand is
recovered at the coefficient-comparison boundary. Its proof uses the general even-fiber sum lemma,
order-preserving mixed-position embeddings, and `PairingOn.ofSplit_reindex`.
The mixed atomic sign depends only on external times.

`Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData` owns the consecutive
interaction-slot representation of each component (`componentOrderedDiagram`), its local times,
and the order-preserving `componentMixedPositionShuffle`. Its slot equivalence undoes each
component's time ordering, applies the fixed leg shuffle, then orders the ambient legs in time.
`componentMixedPairEquiv` uses this same equivalence and its strict monotonicity to
specialize `PairingOn.normalizedPairSigmaEquiv` and preserve normalized endpoint order.
`PairingOn.transport_partner` gives the reindexed partner. An arbitrary slot
permutation can reorder tied interaction blocks: transport both endpoints, but do
not infer equality of the ordered pairings without checking the time hypothesis.
The Fermionic `Amplitude` module supplies the concrete
`ExternalInsertionWickDiagram` label specialization, while thermal kernels, amplitudes, and exchange
signs remain Fermionic consumers.
The generic `PairingOn.interComponentCrossingCount_mod_two_eq_orderedPositionInversions`
identifies residual crossing parity with ordered position inversions, which become block inversions
for a compatible family shuffle. Fermionic `ComponentSign` defines the fixed external regrouping
exchange sign; `ComponentAmplitude` applies the generic crossing-parity identity directly for
the mixed pairing coordinates. Fermionic pairing evaluation applies
`PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter` for the exact crossing decomposition,
then uses the exchange-weight identity in `Common.Thermal.BlochDeDominicis.PairingWeight`.
`MixedComponentShuffle` owns the relative fixed/mixed permutation and its integer-unit sign
decomposition. The Fermionic component modules attach the concrete exchange sign and thermal
pair values.
`Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFactorization` owns thermal pair locality,
normalized-endpoint transport, crossing signs, and pairing factorization for the external-support
and vacuum slot split. `CauchySeries` owns the binary ordered-simplex
integral product identity. `Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum`
owns the vacuum-only ordered quartic Dyson integrand and its sum-to-normalized-partition
coefficient identity, shared directly by TwoPoint and ExternalInsertion fiber consumers.
The Cauchy coefficient proof consumes these vacuum data, fixed-time factorization,
and regularity.
`Fermionic.Diagrammatics.ExternalInsertion.Integral` owns the basic ordered-simplex and Dyson
amplitudes of one diagram, including explicitly ordered interaction slots. `ComponentIntegral`
consumes these amplitudes for the component interaction-order shuffle factorization. `DysonSeries`
and the binary shuffle-integral module consume `Integral` directly, without importing component
factorization.

`Common.symmetricTimeOrderedProduct` averages equal-time products as `½(AB + ζ BA)`.
For homogeneous fermionic operators `ζ = (−1)^(p(A)p(B))`, so bilinears use `+1`
without assuming that the two operators commute. `Common.stableTimeOrderedProduct`
keeps `AB` at a tie; it differs from the symmetric product by `½[A,B]_ζ` there
and agrees at distinct times.
`Common.Diagrammatics.ExternalInsertion.TimeOrder` instead sorts the `2 * E` external
events and `n` interactions by descending time. Ties use ascending external-first rank, even for
two-point amplitudes (`E = 1`).

The [canonical leg order](../../LeanCondensedMatter/SecondQuantization/Common/Diagrammatics/ExternalInsertion/Core/LegOrder.lean)
is independent of pairings and diagram graphs. `orderedExternalInsertionLegField` assigns a
`TimedField` to each canonical leg, and the mixed-time equivalence reads these fields in event order.
Its fibers are Borel, including at ties. A frozen order transports the fermionic pairing and
selects a continuous integrand branch; the actual interaction times still enter its contractions.

`componentDiagramLeg` embeds its local flattened legs back into the ambient fixed enumeration, and
its partner-transport theorem states that this embedding intertwines the restricted and ambient
pairing partners. Restriction keeps exactly the legs whose incident vertex belongs to the component
and uses the general `PairingOn.vertexGraphRestrictAlongEquivIso` to identify its induced simple graph.
The same construction applies to ordinary vertex diagrams with label-dependent arities, including
isolated zero-leg vertices. Parallel contractions and loops remain in the restricted pairing.
The component leg map is strictly monotone in the canonical flattened
order; all component maps together form `componentLegShuffle`, the order-preserving family shuffle
onto the ambient leg set. Its generic block-inversion count measures inter-component leg exchange.
For mixed-time pairings, `componentMixedPairEquiv` applies the same `componentMixedPositionShuffle` to both endpoints to identify
component-local normalized pairs with all ambient mixed-time normalized pairs via the generic
`PairingOn.normalizedPairSigmaEquiv`. Unlike the pure-quartic case, distinct external-insertion
components can interleave in the ambient leg order, so mixed pairing evaluation retains the
residual `PairingOn.interComponentCrossingCount` exchange weight when factoring into local
component contributions. A vacuum component has no external legs, so Common also reindexes its
surviving legs as ordinary quartic legs and exposes the induced four-leg `VertexDiagram`.

The general `PairingOn.ofSplitNormalizedPairEquiv` and `componentMixedPairEquiv` provide
normalized pair decomposition. The private ordered-vacuum pairing transport in
`Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFactorization` handles arbitrary
external arity; strict local order is only needed for orientation-sensitive embeddings and
crossing comparisons. The graph-sum geometry and vacuum-component correspondence belong to
the external-support connectivity layer; the two-point specialization uses the same data at `E = 1`.

Fermionic two-point amplitudes and series use the arbitrary-external insertion layer directly.
The two-point 1PI selection uses the Common external-insertion predicate directly.

The Common imaginary-time vertex sequence is the ordered product of evolved vertex operators.
Its zero and successor equations remain available to recursive consumers; the fermionic flattened
leg product reaches the sequence through the Common row-major product theorem and vertex evolution.
## Linked-cluster ownership

The finite-mode fermionic formal and analytic partition-function endpoints belong to
`Fermionic.Diagrammatics.LinkedCluster`; the two-point endpoint belongs to
`Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment`. The arbitrary-external signed subset
moment and connected source-cumulant endpoints belong to
`Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment`. Their declarations,
hypotheses, and analytic limitations are documented in the
[linked-cluster roadmap](../roadmaps/linked-cluster-theorem.md) and
[completed theorem index](../completed.md).

## Normalized moment and connected-decomposition boundary

The statistics-independent algebraic boundary is owned by `Math.Combinatorics`.
The formal linked-cluster bridge compares `PowerSeries.egfCoeff Z S.card` directly with
`W.objectMoment S`, where `Z` has constant coefficient one and `MultiplicativeWeight` expresses
factorization over connected components.

There is no separate analytic source-functional wrapper in the current API. Finite-mode
external-insertion subset moments and their Koszul-weighted source cumulants are implemented
as formal power series; the physical-H normalization and arbitrary-`μ` connected identity
are proved for `0 ≤ β`. Analytic generating functionals, Grassmann source variables, and
source derivatives remain downstream research targets and should introduce a source abstraction
only when concrete consumers require one.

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

In `Fermionic.ImaginaryTime.BilinearObservable`, finite two- and four-leg observable expansions and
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
`1+ζf`. The fermionic `Thermal.TimedFieldContraction` identifies the `.fermion`
specialization with the grand-canonical mean of the mode number operator through
`grandCanonicalFiniteGibbsExpectation_create_comp_annihilate`. The reverse mean
follows from the CAR as one minus this occupation. The time-ordered Green function,
finite second-quantized observable expectation, and entropy use the same occupation.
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
`Fermionic.Diagrammatics.BilinearObservable` owns the associated normalized connected Dyson
series and finite weighted configuration sum. For finite modes and `0 ≤ τ′ ≤ τ ≤ β`,
`BilinearObservableThermal` identifies the free constant term and proves convergence to the
interacting correlation near zero coupling. The basis-coordinate insertion theorem accepts an
arbitrary one-particle linear map.

The generic bounded one-body response module does not assume a current-density convention.
The symmetrized velocity current `1/2 {v,m}` is a downstream realization, while corrected,
orbital, nonlocal, or otherwise model-specific currents can enter through the same arbitrary
one-body observable boundary.

## Algebraic Fock operator coordinates

`SecondQuantization.Common.Algebra.AlgebraicFock` owns the reusable occupation-basis coordinate API.
The scalar-generic support selection rule `Finsupp.CarriesShift` is owned by
`LinearAlgebra.Finsupp.SupportShift`; particle-number and energy shifts specialize it.
For fixed basis labels, `matrixCoeffLinear m n` is the canonical complex-linear functional on
algebraic-Fock endomorphisms; composition formulas belong there rather than in the trace layer.
The finite-support coordinate expansion belongs to `LinearAlgebra.Finsupp.Operator`, independent
of grading shifts. It uses Mathlib's `Finsupp.linearCombination_apply_of_mem_supported` with
`Finsupp.basisSingleOne`, the same basis used for extensionality.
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

This algebraic coordinate layer is dimension-independent. Ordinary `LinearMap.trace` is only used
for finite configuration types; possibly infinite occupation bases use `Finsupp.tsumTrace` together with
explicit summability hypotheses.

The unnormalized KMS trace rotation and scalar-exchange peel live in
`Common/Thermal/BlochDeDominicis/Unnormalized/PeelFirstTrace.lean`. Diagonal
evolution supplies the energy shift; the summable double series licenses the trace
interchange. `NormalizedTwoPointTrace.lean` additionally needs nonzero partition
and exchange denominators. Finite configurations give summability automatically.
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
