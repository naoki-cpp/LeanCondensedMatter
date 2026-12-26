# Second-quantization terminology

Preferred physical terminology and the corresponding Lean concepts. Use the physical term in prose
and mention an identifier only when the implementation matters.

| Term | Meaning in this project | Primary implementation |
|---|---|---|
| Algebraic Fock space | Finite-support linear combinations of occupation configurations. It is not a completed Hilbert space. | `SecondQuantization/Common/Algebra/AlgebraicFock.lean` |
| Finite Hilbert Fock realization | `EuclideanSpace ℂ Config` for finite `Config`, used to interpret algebraic operators as bounded finite-dimensional operators. | `SecondQuantization/Common/Algebra/FiniteHilbertOperator.lean` |
| Mode index type | A type of one-particle labels. It does not by itself carry a one-particle Hilbert-space structure. | generic `Mode` parameters in `SecondQuantization/Common/Algebra/` |
| Occupation configuration | Fermionic or bosonic occupation data. The zero configuration is not yet the vacuum vector until embedded in Fock space. | `SecondQuantization/Fermionic/Algebra/Occupation.lean`, `SecondQuantization/Bosonic/Algebra/Occupation.lean` |
| Basis state | The algebraic Fock vector associated with one occupation configuration. | `basisState` |
| Matrix coefficient | Coordinate evaluation of an algebraic operator between basis states. Do not call it a Hilbert-space matrix element until a Hilbert realization is specified. | `matrixCoeff` |
| q-commutator (exchange commutator for statistics signs) | `[A,B]ζ = A ∘ B - ζ B ∘ A`, with arbitrary scalar parameter; `ζ = ±1` recovers the usual commutator and anticommutator. See [Generating q-Commutator Identities and the q-BCH Formula (2016)](https://doi.org/10.1155/2016/9598409). It is an algebraic bracket, not a contraction. | `ScalarExchange.qCommutator` in `Math/Algebra/QCommutator.lean`; statistics specialization in `SecondQuantization/Common/Algebra/ExchangeAlgebra.lean` |
| Stable event order | Sort two finite event families by decreasing timestamp in any linearly ordered type, preserving left-first rank at ties. No leg count, commuting assumption, or thermal state is involved. | `Math/Combinatorics/Order/StableEvents.lean` |
| Diagram leg (half-edge) | A labelled slot at an external-insertion or interaction vertex. A Wick contraction line is the pair of partner half-edges, not one slot. An external-insertion leg is paired, not an unpaired tail in [Kaufmann and Ward, §A.1.1](https://arxiv.org/pdf/1312.1269#page=116). | `VertexDiagram` and its `PairingOn` |
| Stable even-width diagram leg order | Expand each external insertion to one leg and each interaction to `2r` legs; quartic is the special case `r = 2`. The same block shuffle assigns mixed-time positions and exchange parity; it does not change leg identities. | `Math/Combinatorics/Order/LegOrder.lean` |
| Time-ordered vertex product | Read the stable event order as a multilinear product of vertex and source factors; the factors need not commute. A pair of external times separates three interaction segments on the strict chamber. | `Math/Combinatorics/Order/StableEventProduct.lean` and `Math/Analysis/OrderedSimplex/EventCut.lean` |
| Imaginary-time ordering | Ordering operator factors by imaginary time, with the exchange sign determined by operator parity. The symmetric and stable products use different equal-time conventions. A thermal expectation is a separate evaluation. | `SecondQuantization/Common/ImaginaryTime/TimeOrdering.lean` |
| Diagonal imaginary-time evolution | Basis-diagonal algebraic evolution by exponential energy factors. It is not automatically an operator exponential on completed Fock space. | `SecondQuantization/Common/ImaginaryTime/DiagonalEvolution.lean` |
| Boltzmann weight | `exp (-β E(i))`. The pure-point definition accepts real `β`; physical applications state any required sign assumption separately. | `QuantumTheory.eigenbasisBoltzmannWeight`, free fermionic/bosonic thermal modules |
| Partition function | The normalized-state denominator obtained by summing positive Boltzmann weights or taking the spectral trace of a Gibbs operator. Reserve the term for the Gibbs specialization, not an arbitrary weight sum. | `QuantumTheory.eigenbasisPartitionFunction`, `QuantumTheory.gibbsOp` |
| Energy-eigenbasis Gibbs state | Density operator constructed directly from a Hilbert basis, real energy levels, and Boltzmann summability; the finite specialization requires no separate state implementation. | `QuantumTheory/Gibbs/Eigenbasis.lean` |
| Density-state expectation | The canonical normalized expectation of a bounded operator in a density state. | `QuantumTheory.DensityOperator.expectation` |
| Finite Gibbs expectation | Density-state expectation of the generic finite pure-point Gibbs state after transporting an algebraic Fock operator to the finite Hilbert realization. | `SecondQuantization.Common.finiteGibbsExpectation` |
| Finite weight sum | An unnormalized sum of arbitrary complex coordinate weights, not a physical state. | ordinary finite sum `∑ n, w n` |
| Thermal contraction | The c-number expectation of an imaginary-time-ordered operator pair in a specified thermal state. It is not the operator identity used to exchange two factors. | finite Gibbs two-point and contraction modules |
| Perfect pairing | A fixed-point-free involution of a type; diagrammatic positions are finite ordered specializations. It is combinatorial and contains no expectation value. | `PairingOn`, `Pairing` in `Math/Combinatorics/PerfectPairing/Core.lean` |
| Pair deletion and reindexing | The induction operation that removes one matched pair and transports the remaining pairing to a smaller index type. It is not a physical process. | `eraseZeroPair` |
| Crossing number | The number of geometrically interleaving paired arcs on a finite linear order, before inserting statistics weights. | `PairingOn.crossingCount` in `Math/Combinatorics/PerfectPairing/Crossing.lean` |
| Statistics weight | `ζ ^ crossingCount`, with `ζ = +1` for bosons and `ζ = -1` for fermions. | `PairingOn.weight` |
| Partition-function normalization of correlators | Division of the source Dyson series by the normalized zero-external-leg Dyson partition series; cancels disconnected vacuum bubbles without imposing connectedness of all external insertions. For two external legs and `0 ≤ β` it equals the connected two-point series; for higher external arity it need not equal the connected series. | `SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/VacuumCancellation.lean` |
| External-bearing / vacuum diagram decomposition | Splits an even-width Wick diagram into all components touching at least one external insertion and a possibly disconnected vacuum diagram. The external-bearing part has no pure-vacuum components, but need not connect all external insertions to one another. | `Math/Combinatorics/PerfectPairing/VacuumDecomposition.lean` |
| Free-Gibbs Wick expansion | Pairing expansion of a mixed-time atomic fermionic field-product expectation in the normalized free Gibbs state; not a pairing rule for an arbitrary interacting Gibbs state. | `SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/VertexCoefficients.lean` |
| Interaction-picture vertex Dyson coefficient | Ordered-simplex expectation of external fields and full quartic interaction-picture vertices in the free Gibbs state, with Dyson sign and fermionic ordering sign distinguished. Its formal series does not establish analytic convergence. | `SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/VertexCoefficients.lean` |
| Bloch–de Dominicis theorem | Pairing expansion of thermal moments in a free or quasifree Gaussian Gibbs state. It is not a theorem for arbitrary interacting Gibbs states. | `SecondQuantization/Common/Thermal/BlochDeDominicis/` |
| Generic expectation pairing recursion | State-independent contract containing normalized expectation, pair values, admissibility, and the first-pair KMS/exchange recurrence. | `ExpectationPairingRecursion` |
| One-particle irreducible (1PI) diagram | A connected diagram with at least one interaction vertex that stays connected after cutting any single internal line. Parallel contractions are separate lines; external lines are not cut. The bare two-point line is excluded. See [Etingof, §3.13, Definition 3.19 and Fig. 8](https://ocw.mit.edu/courses/18-238-geometry-and-quantum-field-theory-spring-2023/mit18_238_s23_week03.pdf#page=20). | `PairingOn.IsBridgeFreeOn` as used in `SecondQuantization/Fermionic/Diagrammatics/TwoPoint.lean` |
| Unamputated two-point contribution from 1PI diagrams | Restricting the diagram sum does not remove the two external propagators from its amplitudes. In contrast, the proper self-energy Σ excludes them; see [Coleman, §8.5, Eqs. (8.129)–(8.130)](https://wiki.physics.udel.edu/wiki_qttg/images/d/d7/BOOK%3Dmany_body_physics.pdf#page=98). | `unamputatedOneParticleIrreducibleTwoPointDysonSeries`; use `PowerSeries.coeff n` for order `n` |
| External-component counting polynomial | At each perturbation order, weights vacuum-free Wick diagrams by a formal variable raised to the number of connected components meeting external insertions. For a nonempty external sector, the degree-one coefficient selects diagrams with all external insertions connected; this does not construct a replicated field theory or imply a source-functional cumulant theorem. | `SecondQuantization/Fermionic/Diagrammatics/DysonDiagramExpansion/Series.lean` |
| External-subset source cumulant | The Koszul-signed partition inversion of vacuum-normalized external-subset moments. For finite fermionic modes and arbitrary even ambient external arity, the formal cumulant equals the connected diagram series at arbitrary real chemical potential. The equality requires `0 ≤ β` only for even selected subsets of size at least four. This is not an analytic Grassmann-source generating functional. | `externalSubsetSourceCumulantSeries`, `grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries` in `SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/SourceCumulants.lean` |
| Linked-cluster theorem | Connected contributions to normalized partition-function logarithms or external-source cumulants, with distinct formal, analytic, and normalization hypotheses. | `Fermionic/Diagrammatics/LinkedCluster/`, `Fermionic/Diagrammatics/TwoPoint.lean`, bosonic formal quartic linked-cluster modules, and `Math/Combinatorics/Cumulant/` |
| Normalized finite-set moment function | A finite-set function normalized to `1` on the empty set; its cumulant is the canonical connected transform. Formal-series coefficients satisfy this normalization when the constant coefficient is one. | `PowerSeries.egfCoeff`, `Finpartition.momentCumulantEquiv` |
| Pure-state projector | The rank-one projector onto the ray spanned by a unit vector. A global phase leaves it unchanged. This is not purification of a mixed state. | `QuantumTheory.pure` |
| Von Neumann entropy | `ENNReal`-valued density-state entropy. It may be infinite outside finite-dimensional or summability-controlled settings. | `QuantumTheory.vonNeumannEntropy` |
| Boltzmann’s principle | Physical identification of `k_B` times von Neumann entropy with thermodynamic entropy. The equality is not formalized. | `docs/model-and-assumptions.md` |

## Naming rules

- Normalization means `f(1) = 1`. See Bratteli and Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, §2.3, for the additional positivity condition on states.
- Reserve “state” and physical expectation values for positive normalized functionals or density
  operators with the required proofs. A response formula may use a variable called `expectation`
  of type `(H →L[ℂ] H) →L[ℂ] ℂ` when only continuity and linearity are needed;
  this does not assert positivity or norm-one normalization. Mathlib's
  `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one` supplies the C*-algebra positivity
  characterization under its stronger hypotheses (see
  [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/CStarAlgebra/PositiveLinearFunctional.lean)).
  For the standard state definition see also
  [Ciaglia et al., *Differential Geometric Aspects of Parametric Estimation Theory for States on Finite-Dimensional C*-Algebras*, §2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7712486/).
- Reserve “Gibbs” and “thermal” for positive Boltzmann specializations, not arbitrary complex
  weights.
- Keep operator reordering, time ordering, pairings, and contractions distinct.
- Distinguish algebraic coordinate identities from completed Hilbert-space operator statements.
- State free/quasifree assumptions whenever invoking a pairings-only thermal expansion.
