# Reviewed simp boundaries

This note records the current semantic review of the project's global `simp` API.

The governing rule is in `conventions.md`: `@[simp]` declares a canonical normal form, not merely a
useful theorem. This file is intentionally asymmetric:

- **Green** entries below are reviewed and intentionally retained in the global simp set.
- Any current `@[simp]` declaration not listed below is **Yellow by default**: it remains available
  while its normal-form role is reviewed, but is not yet endorsed as a permanent global simp rule.
- The **explicit-only** entries at the end are reviewed declarations that must not be global simp
  rules. They remain ordinary theorems for `rw`, `simp only [...]`, or targeted `simp [...]`.

The registry describes the current API rather than a migration history. Update it whenever a
reviewed simp boundary is added, removed, or reclassified. Unlisted global `@[simp]` declarations
follow the Yellow policy above until they are reviewed.

## Green: Analysis

The following declarations are deliberate computation, projection, coercion, zero/identity, or
homomorphic normalization rules:

- `Dyson.coeff_zero`
- `Dyson.coeff_at_zero`
- `Dyson.term_zero`
- `Dyson.term_at_zero`
- `Dyson.evolution_zero`
- `Dyson.evolution_zero_coupling`
- `Dyson.majorant_zero`
- `InternalSpace.trace_pauliBasis`
- `InternalSpace.trace_pauliCombination`
- `InternalSpace.pauliScalarCoefficient_pauliZ_conjugate`
- `InternalSpace.pauliVectorCoefficient_pauliZ_conjugate`
- `symmetrizedProduct_one_right`
- `coe_diagonalExpectationValue_right`
- `diagonalExpectationValue_add`
- `FiniteComponents.internalOperator_apply`
- `SchwartzComponents1D.multiplicationOperator_apply`
- `nonrealResolvent_apply`
- `ConservationLaw.localizationCorrectionCurrentFlux_apply`
- `ConservationLaw.localizationCorrectionCurrentFlux_smul_one`
- `diagonalDet_zero`
- `ConservationLaw.localizedQuantityFunctional_apply`
- `orderedSimplexIntegral_zero`
- `orderedSimplexIntegral_zero_fun`
- `L2Multiplication.multiplicationOperator_apply`
- `boundedUnitaryEvolution_zero`
- `resolventApproximationEvolution_zero`
- `stoneEvolution_zero`
- `Fredholm.diagonalDet_fintype`

## Green: Combinatorics

All current `@[simp]` declarations under `LeanCondensedMatter/Math/Combinatorics/` are Green. They are
constructor equations, equivalence round trips, partner involutions, canonical membership/cardinality
rules, or empty/zero cases. In particular this covers the current simp API in:

- `FiniteSetDecomposition`
- `Order/Finite`
- `Shuffle/BinaryShuffle`
- `Shuffle/SlotShuffle`
- `Shuffle/BinaryShuffleSlots`
- `Shuffle/FamilySlotShuffle`
- `Shuffle/FamilySlotShuffleDecomposition`
- `Shuffle/FamilyOrderShuffle`
- `Shuffle/FinpartitionOrderShuffle`
- `FiniteIndex/DeletedPositions`
- `SetPartition/GraphComponents`
- `Cumulant/Normalized`
- `Cumulant/Moment`
- `Cumulant/Inversion`
- `PerfectPairing/Core`
- `PerfectPairing/Transport`
- `PerfectPairing/Restriction`
- `PerfectPairing/Split`
- `PerfectPairing/Bipartite`
- `PerfectPairing/EraseZero`
- `PerfectPairing/PairEndpoints`
- `PerfectPairing/InsertFirstPair`

## Green: Crystal

All current `@[simp]` declarations in `Crystal/Symmetry`, `Crystal/Lattice`, and
`Crystal/Translation` are Green. They expose canonical membership, coercion, action, reciprocal
basis, and involution rules.

## Green: Permutation

- `constantCoeff_formalTraceLogOneSubSeries`
- `constantCoeff_permutationConnectedCycleSeries`
- `coeff_formalTraceLogOneSubSeries`

## Green: QuantumMechanics

All current `@[simp]` declarations in the following modules are Green:

- `SingleParticle/Continuum/Hamiltonian/Basic1D`
- `SingleParticle/Continuum/Hamiltonian/MaximalLaplacian1D`
- `SingleParticle/Continuum/Hamiltonian/Closed1D`
- `SingleParticle/Continuum/L2/Multiplication1D`
- `SingleParticle/Continuum/L2/Probability1D`
- `SingleParticle/Continuum/Continuity/CurrentRepresentation1D`
- `SingleParticle/Continuum/Continuity/OperatorCurrentBridge1D`
- `SingleParticle/Continuum/Continuity/SchwartzCurrent1D`
- `SingleParticle/Continuum/Continuity/Schwartz1D`
- `SingleParticle/Continuum/Continuity/FiniteDimensional`
- `SingleParticle/Continuum/Continuity/SchwartzSpinCurrent1D`

The remaining reviewed declarations are also Green:

- `ContinuumSchrodingerEvolution1D.norm_propagator_apply`
- `electromagneticChargeCurrentValue1D_eq_charge_mul_probabilityCurrent`
- `gaugeCovariantDerivativeValue1D_re`
- `gaugeCovariantDerivativeValue1D_im`

## Green: QuantumTheory

The following declaration families are deliberate API normalization boundaries:

- `QuantumTheory.isPureDensity_pure`
- all current simp rules in `LinearResponse/Dynamics/Free`
- `LinearPMap.stoneEvolutionUnitaryGroup_apply`
- `DensityOperator.normalizePositive_op`
- all current simp rules in `LinearResponse/Frequency/AdiabaticSwitching`
- all current simp rules in `LinearResponse/FrequencyDomain`
- all current simp rules in `POVM/Discrete`
- `NormalizedExpectation.pullback_apply`
- all current simp rules in `LinearResponse/Lehmann/FiniteTable`
- all current simp rules in `LinearResponse/PictureEquivalence`
- all current simp rules in `LinearResponse/RetardedSusceptibility`
- `gibbsState_op`
- `ConservationLaw.heisenbergEvolution_apply`
- `QuantumTheory.ConservationLaw.heisenbergTransportFunctional_apply`
- `QuantumTheory.ConservationLaw.heisenbergSourceFunctional_apply`
- all current simp rules in `LinearResponse/KuboFormula`
- `DensityOperator.realTrace_op_eq_one`
- `DensityOperator.trace_eq_one`
- `ResponseChannel.fixed_contactExpectation`
- `DensityOperator.expectation_op`
- `eigenbasisDensityOperator_apply_basis`
- `DensityOperator.ofFiniteDimensional_op`
- `DensityOperator.expectation_id`
- `perturbedDensityOperator_zero_coupling`
- `timeDependentInteractionPerturbation_sourceCoupledPerturbation`
- `timeDependentInteractionPropagator_zero_coupling`
- `timeDependentInteractionPropagator_zero_time`
- `gibbsEquilibriumDistribution_probability`
- `finiteTimeAdiabaticTransform_zero_time`
- `eigenbasisGibbsDensityOperator_apply_basis`
- all current simp rules in `LinearResponse/AdiabaticSwitching` except
  `not_adiabaticIntegrable_zero_rate`
- `orderedLehmannEnergyGap`
- `orderedLehmannTransitionWeight`
- `orderedLehmannTransitionData_energyGap`
- `orderedLehmannTransitionData_weight`
- `lehmannDenominator_re`
- `norm_timeTerm`
- `eigenbasisTransitionData_energyGap`
- `eigenbasisTransitionData_weight_diag`
- `norm_freePropagator_apply`
- `DensityOperator.toNormalizedExpectation_apply`
- `timeDependentPerturbedNormalizedExpectation_apply`

## Green: SecondQuantization

All current `@[simp]` declarations under `LeanCondensedMatter/SecondQuantization/` are Green.
The reviewed set consists of basis-state and occupation evaluation rules, vacuum/zero cases,
creation/annihilation actions, CAR-related involutions, equivalence and reindexing round trips,
imaginary-time event/leg constructors, diagram component projections, finite compatibility bridges,
Dyson order-zero rules, and thermal normalization rules.

This broad approval is intentional: the reviewed rules normalize domain-specific constructors to
their canonical basis, slot, component, or zero/identity forms. It does not authorize future
representation-expansion theorems merely because they live under `SecondQuantization`; new simp
rules must still satisfy the general policy.

The bosonic one-particle computation rules reduce distinguished basis/vacuum actions
to their canonical occupation or amplitude form:

- `SecondQuantization.Bosonic.create_fockVacuum`
- `SecondQuantization.Bosonic.oneParticleEmbedding_single`
- `SecondQuantization.Bosonic.annihilate_oneParticleEmbedding`

Finite-mode field and rank-one lifting computations have canonical normal forms:

- `SecondQuantization.Bosonic.createVector_single`
- `SecondQuantization.Bosonic.annihilateVector_single`
- `SecondQuantization.Bosonic.secondQuantization_rankOne`

## Green: Transport

The following current simp boundaries are Green:

- all current simp rules in `Resolvent/Basic`
- `FiniteDisorderEnsemble.average_const` — a normalized average of a constant family reduces to its value.
- `ConductivityTensor.hallComponent_self`
- `StaticStredaResponseMatrix.fermiSea_self`
- `energySq_neg_momentum`
- `oppositeBand_lower`
- `oppositeBand_upper`
- `oppositeBand_oppositeBand`
- `bandSign_oppositeBand`
- `bandSign_lower`
- `bandSign_upper`
- `bandEnergy_lower`
- `bandEnergy_upper`
- `retardedAdvancedLadderCLM_apply`
- `resummedLadderVertex_smul`
- all current simp rules in `QuantumTheory/Occupation/ZeroTemperature`
- all current simp rules in `QuantumTheory/Occupation/BandFilling`
- `pauliGreenDenominatorOfRegulator_neg_momentum`
- `pauliGreenScalarCoefficientOfRegulator_neg_momentum`
- all current simp rules in `Transport/Disorder/InPlaneLadder`
- `energySq_polar`
- `energy_polar_eq_radial`
- `finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_zero_disorder`
- `finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_im`
- all current simp parity rules in `Math/Analysis/PolarFourier`
- `trace_bandProjector`
- `bandSign_sq`
- `inPlanePauliVertexCLM_apply`
- `interbandEnergyGap_oppositeBand`
- `gaussianCrossedTraceKernel_psi_im`
- `finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_zero_disorder`
- `finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_zero_disorder`
- `finiteCutoffContinuumBornDysonLadderRegular_zero_disorder`
- `finiteCutoffContinuumBornDysonLadderSolvedVector_zero_disorder`
- `pointwiseEigenbasisData_energy`
- `pointwiseEigenbasisData_hamiltonianDerivative`
- `finiteCutoffContinuumBornSelfEnergyCoefficient_zero_disorder`
- `continuumBornRetardedAdvancedPauliXRadialIntegrand_y_massless`
- `finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient_y_massless`
- `finiteCutoffContinuumBornDysonDenominator_zero_disorder`
- `finiteCutoffContinuumBornDysonGreenOperator_zero_disorder`
- `hamiltonian_eq_pauliCombination`
- `AheScalingParameters.finiteBroadeningPair_sxx`
- `AheScalingParameters.zeroBroadeningPairAtDisorder_sxx`
- `AheScalingParameters.zeroBroadeningPair_sxx`
- `Lorentzian.strictThresholdPoleWeight_of_below`
- `Lorentzian.strictThresholdPoleWeight_of_above`
- `Lorentzian.strictThresholdPoleWeight_at_cutoff`
- `currentOperator_eq_charge_smul_velocityOperator`

## Green: completed fermionic fields

- `SecondQuantization.Fermionic.star_completedCreate` — the adjoint of a mode creation operator
  normalizes to the existing annihilation operator, consistently with the finite realization.
- `SecondQuantization.Fermionic.completedCreateField_basisState` — a mode-basis coefficient
  vector evaluates the extended field to the existing mode creation operator.

## Explicit-only reviewed boundaries

These declarations are intentionally ordinary theorems rather than global simp rules. Their use is
a substantive proof step, a coordinate/representation expansion, a model-specific specialization,
or a concrete example computation.

- `symmetrizedProduct_apply` — explicit endomorphism representation expansion of the bilinear symmetric product; preserve the bundled product and its linearity by default.
- `zetaCommutator_apply` — explicit expansion of the scalar exchange bracket into nested endomorphism applications; preserve the bracket for algebraic exchange identities by default.
- `finiteDimensionalOperatorTrace_apply` — explicit representation bridge from the bundled continuous trace functional to `LinearMap.trace`; preserve the bundled functional for general linearity and trace identities.
- `PairingOn.restrictAlongEquiv_partner_symm_val` — explicit change of coordinates from a restricted pairing to the ambient partner; retain the basic subtype coercion rule `PairingOn.restrict_partner_val` instead.
- `PairingOn.partner_splitLeft`, `PairingOn.partner_splitRight` — conditional restriction bridges that introduce local pairing coordinates from an ambient partner; use explicitly when the splitting is part of the argument.

- `finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge_zero_disorder` — conditional clean-limit representation bridge; use explicitly rather than rewriting the regulated surface trace globally.
- `finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_psi_im` — reality preserved by real-space integration; apply explicitly at the physical conductivity boundary.
- `pauliGreenDenominator_radial_re`, `pauliGreenDenominator_radial_im` — explicit polynomial coordinate expansions of the radial Green denominator.
- `pauliGreenDenominatorOfRegulator_polar`, `pauliGreenScalarCoefficientOfRegulator_polar` — explicit polar-to-radial reduction in the MassiveDirac model.
- `finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_neg_radius`, `finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius` — radial inversion as matrix conjugation, not a global normal form.
- `pauliGreenPauliCoefficientOfRegulator_neg_momentum` — axis-dependent momentum inversion expands to a signed coefficient; apply explicitly.
- `Combinatorics.crossingCount_pairingAdjacent`, `Combinatorics.crossingCount_pairingCrossing`,
  `Combinatorics.crossingCount_pairingNested` — concrete four-position examples, not general pairing normalization rules.
- `QuantumTheory.Models.RashbaExchange.berryCurvature_exchange_zero`,
  `QuantumTheory.Models.RashbaExchange.berryCurvature_rashba_zero`,
  `QuantumTheory.Models.RashbaExchange.berryCurvature_oppositeBand` — model-specific parameter limits and band symmetry of the totalized curvature formula; use explicitly.
- `SecondQuantization.Common.finiteDimensionalOperatorTrace_finiteAnalyticBasis` — occupation-basis coordinate expansion; the generic trace evaluation remains the global normal form.

- `InternalSpace.dotProduct_pauliAxis` — explicit x/y/z coordinate expansion.
- `eigenbasisBoltzmannWeight_pos` — positivity fact, not normalization.
- `eigenbasisBoltzmannWeight_nonneg` — positivity fact, not normalization.
- `eigenbasisGibbsProbability_nonneg` — positivity fact, not normalization.
- `LinearResponse.not_adiabaticIntegrable_zero_rate` — analytic side-condition theorem.
- `ResponseChannel.finiteTimeAdiabaticResponse_fixed` — expands a named response to an interval integral.
- `finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_re` — explicit logarithmic boundary formula.
- `finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im` — explicit boundary-value formula.
- `PowerSeries.coeff_one_logOf` — derived order-one logarithm identity on the generic Mathlib power-series API.
- `AheScalingParameters.finiteBroadeningPair_sxy` — uses rotational closure to identify the Hall projection with ordered `xy`.
- `AheScalingParameters.zeroBroadeningPairAtDisorder_sxy` — uses the proved Hall-projection identity at the zero-broadening boundary.
- `AheScalingParameters.zeroBroadeningPair_sxy` — stored-disorder specialization of that Hall-coordinate identification.
