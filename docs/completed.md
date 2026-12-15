# Completed

Selected targets with kernel-checked implementations. See the roadmaps for hypotheses and
unproved generalizations; in particular, the bosonic Dyson endpoint is coefficientwise formal.

| Target | Track | Lean declaration(s) | Source |
|---|---|---|---|
| Continuous functional calculus acts on eigenvectors by evaluation | C | `cfc_apply_eigenvector` | `LeanCondensedMatter/Math/OperatorTheory/Spectral/FunctionalCalculus.lean` |
| Canonical density-state purity `Tr(ρ²)` and maximal-purity characterization | A/C | `QuantumTheory.purity`, `QuantumTheory.purity_nonneg`, `QuantumTheory.purity_le_one`, `QuantumTheory.purity_pure`, `QuantumTheory.isPureDensity_iff_purity_eq_one`, `QuantumTheory.DensityOperator.expectation_op` | `LeanCondensedMatter/QuantumTheory/DensityOperator/Purity.lean` |
| Space symmetries modulo translations are isomorphic to the point group | A/C | `LeanCondensedMatter.Crystal.AtomicConfiguration.quotientTranslationEquivPointGroup` | `LeanCondensedMatter/Crystal/PointGroup.lean` |
| Planar crystallographic restriction on element orders | A/C | `LeanCondensedMatter.Crystal.AtomicConfiguration.pointGroup_crystallographic_restriction` | `LeanCondensedMatter/Crystal/Classification.lean` |
| Full finite-dimensional lattice double reciprocity | A/C | `LeanCondensedMatter.Crystal.reciprocalLattice_reciprocalLattice` | `LeanCondensedMatter/Crystal/Lattice.lean` |
| Finite-support orbital Fourier intertwining and reciprocal periodicity | A/C | `LeanCondensedMatter.Crystal.cellFourier_comp_orbitalHopping`, `LeanCondensedMatter.Crystal.periodicBlochMatrix_periodic` | `LeanCondensedMatter/Crystal/OrbitalBloch.lean` |
| Unweighted finite collision sum vanishes for every input iff row and column sums agree | C/E | `sum_finiteCollision_eq_zero_iff` | `LeanCondensedMatter/Math/LinearAlgebra/FiniteCollision.lean` |
| Fermi-circle first harmonic for continuous reflection-symmetric kernels; stationary current at a matched positive lifetime | E | `QuantumTheory.Transport.circleCollision_firstHarmonic`, `QuantumTheory.Transport.circleCollision_stationary_electricField`, `QuantumTheory.Transport.circle_electricField_current_eq` | `LeanCondensedMatter/Transport/Analysis/FermiSurface.lean` |
| Metallic Massive Dirac stationary Born collision current and scaled RTA coefficient | E | `QuantumTheory.Models.MassiveDirac.stationaryBornFermiCircle_current_eq`, `QuantumTheory.Models.MassiveDirac.disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq` | `LeanCondensedMatter/Models/MassiveDirac/Conductivity/Longitudinal/BornRelaxationTime.lean` |
| Stone correspondence between self-adjoint partial operators and strongly continuous unitary groups | A/C | `LinearPMap.unitaryGroupGenerator_stoneEvolutionUnitaryGroup`, `LinearPMap.stoneEvolutionUnitaryGroup_unitaryGroupGenerator` | `LeanCondensedMatter/Math/OperatorTheory/Unbounded/ResolventEvolution.lean` |
| Finite-family complex scalar ordered-simplex product-to-shuffle identity | B/C | `Combinatorics.FamilySlotShuffleTo.sum_integral_eq_mul_prod`, `Combinatorics.FamilySlotShuffleTo.sum_fixedSizeOwner_integral_eq_prod` | `LeanCondensedMatter/Math/Analysis/OrderedSimplex/FamilyShuffle.lean` |
| Explicit partition-lattice Möbius formula | B | `Finpartition.mu_bot_top_eq_factorial`, `Finpartition.mu_bot_top_eq_factorial_ite`, `Finpartition.mu_to_top_eq_factorial`, `Finpartition.mu_eq_prod_factorial` | `LeanCondensedMatter/Math/Combinatorics/SetPartition/MobiusFormula.lean` |
| Finite-set moment–cumulant inversion | B | `Finpartition.momentFromCumulant_cumulantFromMoment`, `Finpartition.cumulantFromMoment_momentFromCumulant` | `LeanCondensedMatter/Math/Combinatorics/Cumulant/Inversion.lean` |
| Moment EGF / classical cumulant bridge | B | `Combinatorics.egfCoeff_logOf_eq_cumulantFromMoment` | `LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean` |
| Formal-log coefficient / connected-decomposition bridge | B/C | `Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` | `LeanCondensedMatter/Math/RingTheory/PowerSeries/Cumulant.lean` |
| Replica-method formal-log / connected-decomposition bridge | B/C | `Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica` | `LeanCondensedMatter/Math/RingTheory/PowerSeries/Replica.lean` |
| Pure-point Gibbs density for a nonempty basis and summable Boltzmann weights | A/C | `QuantumTheory.eigenbasisGibbsDensityOperator` | `LeanCondensedMatter/QuantumTheory/Gibbs/Eigenbasis.lean` |
| Free-boson heat operator (β > 0, nonnegative energies): unit norm and trace-class criterion | C/D | `SecondQuantization.Bosonic.norm_completedFreeHeatOperator`, `SecondQuantization.Bosonic.completedFreeHeatOperator_isTraceClass_iff`, `SecondQuantization.Bosonic.completedFreeHeatOperator_trace_eq_grandCanonicalPartitionFunction_zero` | `LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/Completed/FreeGibbs.lean` |
| Finite-mode bosonic formal linked clusters for even-leg vertices with β(εᵢ − μ) > 0 | D | `SecondQuantization.Bosonic.factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude` | `LeanCondensedMatter/SecondQuantization/Bosonic/Diagrammatics/LinkedCluster.lean` |
| Bloch–de Dominicis pairing for finite Gibbs thermal eigenoperators with scalar exchange and nonzero recursion denominators | A/D | `SecondQuantization.Common.BlochDeDominicis.finiteGibbsExpectation_prod_eq_sum_pairing` | `LeanCondensedMatter/SecondQuantization/Common/Thermal/BlochDeDominicis/GibbsExpectation/Recursion.lean` |
| Even-leg Dyson factorization for continuous vertex factors and measurable, locally bounded pairing evaluations | D | `SecondQuantization.Common.vertexDysonAmplitude_eq_prod_components` | `LeanCondensedMatter/SecondQuantization/Common/Diagrammatics/VertexDysonAmplitude.lean` |
| Fermionic linked clusters: positive-order formal log coefficients (finite modes, even-leg vertices, all real β) | D | `SecondQuantization.Fermionic.factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude` | `LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Theorem.lean` |
| Finite-configuration Dyson series sums to the interacting partition function (β ≥ 0) | D | `SecondQuantization.Common.hasSum_dysonTraceCoeff_analyticDysonPartitionFunction`, `SecondQuantization.Common.hasFPowerSeriesAt_analyticDysonPartitionFunction` | `LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticDysonPartitionFunction.lean` |
| Entire one- and two-insertion traces (finite configurations, nonnegative intervals, no normalization); two-insertion integral under measurability, local bounds and ordered-trace agreement | D | `SecondQuantization.Common.hasSum_dysonOneInsertionTraceCoeff`, `SecondQuantization.Common.hasSum_dysonTwoInsertionTraceCoeff`, `SecondQuantization.Common.hasFPowerSeriesAt_dysonOneInsertionTrace`, `SecondQuantization.Common.hasFPowerSeriesAt_dysonTwoInsertionTrace`, `SecondQuantization.Common.orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff` | `LeanCondensedMatter/SecondQuantization/Common/Perturbation/AnalyticDysonInsertion.lean` |
| One- and two-cut Dyson integral factorization for continuous interactions | C/D | `Dyson.orderedSimplexCutIntegral_map_prod`, `Dyson.orderedSimplexTwoCutIntegral_map_prod` | `LeanCondensedMatter/Math/Analysis/Dyson/OrderedSimplex.lean` |
| Fermionic linked clusters: positive-order log derivatives at zero coupling (finite modes, even-leg vertices, β ≥ 0) | D | `SecondQuantization.Fermionic.iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude` | `LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Analytic.lean` |

## Fermionic external insertions

These formal Dyson identities assume finitely many modes, number-conserving quartic vertices and β ≥ 0.
The moment and cumulant identities cover every subset of an even family of external fields.
The declarations are in [ExternalSubsetMoment.lean](../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/ExternalInsertion/ExternalSubsetMoment.lean) (track D).

| Target | Lean declaration(s) |
|---|---|
| Koszul-signed moment decomposition and connected source cumulants at supplied energies | `SecondQuantization.Fermionic.externalSubsetMomentSeries_eq_signedConnected`, `SecondQuantization.Fermionic.externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries` |
| Physical-H moments, partition normalization and connected source cumulants at any real μ | `SecondQuantization.Fermionic.grandCanonicalExternalSubsetMomentSeries_eq_signedConnected`, `SecondQuantization.Fermionic.grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries`, `SecondQuantization.Fermionic.grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries` |
| Partition-normalized two-point series equals the connected series at any real μ | `SecondQuantization.Fermionic.partitionFunctionNormalizedTwoPointDysonSeries_eq_connectedTwoPointDysonSeries` |

For assumptions and open extensions, see the [linked-cluster roadmap](roadmaps/linked-cluster-theorem.md)
and [completed-space boundary](roadmaps/completed-space-and-infinite-mode.md).
