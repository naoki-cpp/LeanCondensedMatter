# Retained theorem audit declarations

The theorem catalog exposes structural review signals such as low compiled-consumer count,
direct-wrapper status, and terminal status. None of these signals is automatic evidence that a
public theorem should be removed. A declaration remains public when it is the canonical statement
of an independently useful mathematical or physical fact, a deliberate simplification boundary, or
a stable domain-level API.

The theorem entries in the list below have been semantically reviewed and are intentionally retained
when structural audit signals might otherwise suggest removing them. Other structural API contracts are
listed separately at the end of this document and are not retained theorem exceptions.

`scripts/TheoremCatalog.lean` records full-name mentions and unambiguous
short-name mentions from this document as the
`retainedMention` attribute. Retained declarations keep their structural attributes in the full
catalog but are omitted from terminal, single-consumer, and direct-wrapper review queues so those
queues represent unresolved audit work.

This list is not a compatibility promise. Reassess an entry if its statement, ownership, attributes,
or consumer structure changes.

During a physics-facing documentation audit, record a physically meaningful terminal theorem
here when it is not already protected by a `docs/completed.md` mention. The same applies to
independently useful physical endpoints with a single-consumer or direct-wrapper review signal;
do not list routine proof-routing lemmas or declarations without a current structural signal.

Entries with no current structural review signal are ordinary retained public APIs, not
exceptions requiring catalog suppression; they are omitted from this registry without
removing their declarations or changing their visibility.

Compiled-consumer counts can miss source-level references erased during proof elaboration.
Check source references and the role of a declaration in public constructions before
using a zero-consumer signal as grounds for changing its retention.

## Retained declarations

- `LinearMap.symmetrizedProduct_eq_mul_sub_half_lie` — the symmetric localization equals left multiplication with the half-commutator correction; also yields ordinary multiplication for commuting factors.
- `QuantumMechanics.SingleParticle.lie_position_orbitalAngularMomentum_of_canonical` — the infinitesimal orbital action on position for canonical position-momentum commutators.

- `QuantumTheory.LinearResponse.fluxRetardedResponse_eq_symmetrized_add_correction` — corrected-current retarded-response decomposition on exact differentials for any linear observable realization.
- `QuantumTheory.LinearResponse.fluxRetardedResponse_eq_symmetrized_of_commutes` — physical commuting-localizer limit of the corrected-current response.
- `QuantumTheory.LinearResponse.fluxRetardedResponse_eq_symmetrized_smul_one` — scalar transported quantity has no localization-correction contribution to the retarded response.

- `Combinatorics.SlotShuffle.leftSlot_consRight` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `Combinatorics.SlotShuffle.rightSlot_consRight_zero` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `Combinatorics.SlotShuffle.rightSlot_consRight_succ` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `QuantumTheory.coe_bornProbability` — identifies the complex embedding of a measurable event's Born probability with the canonical density expectation of its effect.
- `SecondQuantization.Common.analyticDysonPartitionFunction_zero` — canonical `@[simp]` zero-coupling specialization of the interacting analytic partition function to the finite pure-point Gibbs partition function.
- `SecondQuantization.Common.completedPhaseMultiplier_apply` — canonical `@[simp]` coordinate-action rule for the isometric phase multiplier, exposing the public completed-Fock API.
- `SecondQuantization.Common.completedPhaseMultiplier_basisState` — canonical `@[simp]` basis-state evaluation of the isometric phase multiplier, even though it specializes the bounded diagonal-operator rule.
- `SecondQuantization.Common.completedReindex_basisState` — canonical `@[simp]` basis-state transport under the completed-Fock reindexing isometry, including the inverse equivalence.
- `SecondQuantization.Fermionic.anticomm_create_annihilate` — physical creation-first canonical anticommutation relation; the symmetric operator-order identity remains part of the public fermionic algebra API.
- `SecondQuantization.Fermionic.toggleOccupationEquiv_symm` — canonical `@[simp]` involution law for the occupation-toggle equivalence, providing a public normalization rule for reversed toggles.

- `QuantumMechanics.SingleParticle.Continuum.ContinuumSchrodingerEvolution1D.totalProbability1D_l2_propagator` — conservation of Born probability directly on the physical Hilbert space, without a Schwartz representative assumption.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.orbitalDipoleDerivative_eq` — with the position projector on site zero, the two-site orbital dipole derivative equals the onsite crystal-field torque minus the outgoing conventional orbital current.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.orbitalChargeForceResponse_eq_neg_reverse` — the two-site Gibbs model gives the signed orbital/charge force-response exchange with actual coordinate-conjugation time reversal; not a transverse Hall or nonzero-coefficient claim.
- `QuantumTheory.Transport.KuboTimeReversalData.displacementForceResponse_reverse` — signed fixed-positive-rate reciprocity of intensive current responses to conjugate displacement forces, including the derived contact without a separate covariance assumption.
- `QuantumTheory.Transport.KuboTimeReversalData.conductivityFamily_reverse` — signed exchange of finite-time mixed transport coefficients with independently chosen observable parities and matching contact covariance.
- `QuantumTheory.Transport.KuboTimeReversalData.conductivityFamily_isOnsagerReciprocal_iff` — finite-time unsigned Onsager reciprocity iff every nonzero coefficient connects equal parities, given stationary density and microscopic contact covariance.
- `SecondQuantization.Bosonic.grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` — explicit-chemical-potential free-boson Wick/Bloch–de Dominicis factorization for the named grand-canonical Gibbs expectation; retain the physically meaningful pairing endpoint.
- `SecondQuantization.Common.grandCanonicalPartitionFunction_pos` — grand-canonical partition-function positivity for an occupation basis with a vacuum; this is the normalization boundary for full-Fock Gibbs states and sector probabilities.

- `Dyson.hasSum_intervalIntegral_integrand_of_bound` — generic dominated-convergence result exchanging an interacting Dyson/Volterra series with the Bochner interval integral under explicit continuous bounded-interaction hypotheses; this is an independent analytic endpoint, not a disposable one-consumer proof wrapper.
- `Dyson.majorant_norm_mul_le_pow_mul_majorant` — independent unit-coupling-ball termwise factorial-majorant inequality factoring out an arbitrary power of coupling; retain the reusable estimate rather than inlining its nontrivial proof into the only current evolution-remainder consumer.
- `QuantumTheory.Models.OrbitalRelaxation.orbitalRate_eq` — canonical analytic expression for the finite-model orbital relaxation rate, exhibiting its common Cartesian-axis value and distinct crystal-field coefficients; the sole nonnegativity consumer does not make this physical result a proof-only wrapper.
- `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_periodic` — Reciprocal-lattice periodicity of the real Berry curvature of a supplied smooth periodic orthogonal-projector family; a physical Bloch-geometric endpoint, not a Chern-integrality claim.
- `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_eq_pointwiseBerryCurvature_of_rankOne` — Local rank-one projector/eigenvector Berry-curvature identification under explicit projector and derivative equalities, without assuming a global eigenvector gauge.
- `QuantumTheory.Models.MassiveDirac.berryCurvature_neg_mass` — Reversal of the massive-Dirac algebraic Berry curvature under reversal of the time-reversal-breaking mass; this is a model symmetry, not curvature geometry at a degeneracy.
- `QuantumTheory.Models.MassiveDirac.pointwiseBerryCurvature_xy_eq_berryCurvature` — Nondegenerate-band identification of the physical x-y eigenbasis Berry curvature with the closed massive-Dirac formula; retain the geometric model endpoint.
- `QuantumTheory.Models.RashbaExchange.forceMatrixBerryCurvature_eq_berryCurvature` — Nondegenerate Rashba-exchange interband force-matrix curvature equals the closed model Berry curvature, with nonzero spin-orbit splitting explicitly required.
- `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityTensor_hallComponent_eq_zero_of_ne` — Finite-cutoff vanishing of off-diagonal Hall conductivity for the specified isotropic one-band parabolic benchmark, without extrapolation to magnetic or multiband models.
- `QuantumTheory.Models.Parabolic2DEG.broadeningTransportLifetime_mul_lorentzianNormalization_eq_bastinStredaTracePrefactor` — Physical finite-broadening normalization τ_η(η/π) = ℏ/(2π) under explicit regularity; an independently meaningful Drude/Kubo convention check, not a zero-broadening limit.
- `QuantumTheory.Models.MassiveDirac.berryCurvature_massless` — Massless limit of the model's algebraic Berry-curvature formula is zero; a useful band-symmetry benchmark, not a claim that the degeneracy itself has a regular eigenvector gauge.
- `QuantumTheory.Models.MassiveDirac.tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop` — The occupation-derived finite-cutoff Berry weight tends to the metallic continuum value as the UV cutoff increases under |m| ≤ εF; this is a physical weight limit, not an unrestricted lattice/Chern theorem.
- `QuantumTheory.Models.MassiveDirac.intrinsicHallPrefactorFromMomentumMeasure_eq` — The 2D physical-momentum Berry/Kubo prefactor reduces to −e²/h, retaining the 2π and ℏ normalization convention of the model; the Lean identity uses totalized real-field division.
- `QuantumTheory.Models.MassiveDirac.tendsto_intrinsicHallConductivityCutoff_atTop` — The occupation-derived clean intrinsic Hall conductivity converges as the UV momentum cutoff is removed under |m| ≤ εF, including the massless endpoint; do not infer a disorder or thermodynamic limit.
- `QuantumTheory.Models.MassiveDirac.cleanBandFockHallDensity_eq_neg_chargeSq_berryCurvature` — Gauge-free identification of a clean occupied-band full-Fock Hall current block with minus charge squared times massive-Dirac Berry curvature; retains the Kubo-to-geometric physical meaning.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseDiagonalFockHallResponse_re` — Positive-broadening pointwise Hall response of an arbitrary normalized diagonal two-mode Fock state tends to its band-occupation-weighted clean limit; the weights are many-body occupation marginals.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseGrandCanonicalFockHallResponse_re` — Grand-canonical pointwise full-Fock Hall response tends to the Fermi–Dirac-weighted clean band result with explicit β and μ under positive ℏ and a nonzero band gap; not an infinite-volume Gibbs theorem.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseFockHallResponse_re` — Positive-broadening pointwise two-band Fock Hall response for a fixed occupied configuration tends to the sum of clean occupied-band contributions under nondegeneracy; a finite-mode Kubo endpoint.
- `QuantumTheory.Models.MassiveDirac.tendsto_disorderStrength_mul_bornRtaLongitudinalConductivityClosedForm` — Weak-disorder finite closed-form Born/RTA scaling: disorder strength times metallic longitudinal conductivity tends to a finite coefficient as positive disorder strength vanishes; not an exact ladder or DC Kubo limit.
- `QuantumTheory.Models.Parabolic2DEG.currentOperator_isSelfAdjoint` — Hermiticity of the signed-charge-times-velocity current operator for the specified parabolic 2DEG, a direct finite-model observable property rather than a proof-routing lemma.
- `QuantumTheory.Models.Parabolic2DEG.finiteBroadeningRadialKernel_eq_integral` — Exact reduction of the one-band operator trace to the radial kernel with polar Jacobian, rather than a general claim about isotropy in multiband models.
- `QuantumTheory.Models.RashbaExchange.two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature` — At nonzero spin-orbit splitting, the squared-gap-normalized interband imaginary current block equals signed-charge-squared Rashba–exchange Berry curvature; gauge-independent finite-band physics.
- `QuantumTheory.Models.RashbaExchange.interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature` — Antisymmetric interband current-block difference reproduces minus charge-squared Rashba–exchange Berry curvature away from the two-band degeneracy; a finite-model Bastin/Berry bridge.
- `QuantumTheory.Models.RashbaExchange.regularizedBastinTraceIntegrand_eq_projectorBastinTraceIntegrand` — The finite-broadening Bastin trace equals its exact two-band projector-resolvent decomposition when the spin-orbit gap and regulator are nonzero; neither zero-broadening nor thermodynamic limits follow.
- `QuantumTheory.Models.OrbitalRelaxation.octahedral_momentumRate` — Exact degree-one collision rate for the six-direction octahedral scattering kernel, I₁ = 2W(-1) + 4W(0); the single transport-sum consumer does not make the rate disposable.
- `QuantumTheory.Models.OrbitalRelaxation.octahedral_degreeTwoRate_eq_legendre` — Six-direction Legendre-weighted degree-two scattering loss identity; retains the finite-angular benchmark without claiming equality to an SO(3) integral.
- `QuantumTheory.Models.OrbitalRelaxation.octahedral_polarization_eq_exp` — Exponential orbital-polarization decay at the six-direction quadrupole rate, conditional on an explicitly supplied quasistationary kinetic closure.
- `QuantumTheory.Models.OrbitalRelaxation.sphericalAverage_orbitalDoubleCommutator` — Exact continuous spherical average of the finite spin-1 orbital double commutator, with the physical quartic crystal-field coefficient; not an arbitrary Fermi-surface average.
- `QuantumTheory.Models.OrbitalRelaxation.continuousZonalCollisionAtNorth_P2` — Continuous degree-two Legendre collision-loss identity at the reference incoming pole; independent of a full all-directions Funk–Hecke theorem.
- `QuantumTheory.Models.OrbitalRelaxation.quadraticZonal_degreeTwoRate` — Exact continuous degree-two relaxation rate I₂ = a + c/5 for the anisotropic zonal kernel W(μ) = a + cμ²; paired with the degree-one rate, this fixes the range of the scattering-time ratio.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.FiniteSCBASolution.selfEnergy_sub_eq_secondMoment_green_sub` — Physical retarded-minus-advanced SCBA self-energy difference equals the same canonical finite-disorder second-moment map acting on the Green-operator difference; this is conditional on supplied SCBA fixed-point data, not an exact-disorder-average identity.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.FiniteSCBASolution.isSelfEnergy` — Both spectral sides of a supplied finite SCBA solution satisfy the abstract Dyson self-energy identities, using the same consistent retarded/advanced construction; the theorem does not prove nonlinear SCBA solution existence.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.FiniteSCBASolution.green_isUnit` — Retarded and advanced SCBA Green operators of the supplied solution are two-sided invertible with their corresponding dressed shifts; an operator-theoretic property of this conditional SCBA construction, not a zero-regulator limit.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.ChargeSymmetry.of_impurityPotential_commute` — Pointwise commutation of each impurity potential and the clean Hamiltonian with a charge observable suffices for the finite second-moment charge-equivariance interface used by the conditional ladder Ward theorem.
- `QuantumTheory.Transport.ConductivityTensor.symmetricComponent_zero_one_eq_zero_of_isQuarterTurnInvariant` — Quarter-turn invariance of a supplied planar conductivity tensor forces its symmetric transverse component to vanish, while an antisymmetric Hall component remains permitted; no microscopic symmetry realization is presumed.
- `QuantumTheory.Transport.ConductivityTensor.longitudinal_zero_eq_one_of_isQuarterTurnInvariant` — Quarter-turn invariance forces equal x and y longitudinal conductivity components of the planar tensor, independently of a possible Hall part; the tensor symmetry is an explicit hypothesis.
- `QuantumTheory.Transport.ConductivityTensor.hallComponent_zero_one_eq_of_isPlanarIsotropic` — For a planar-isotropic conductivity tensor, the Hall projection equals the ordered xy component because the reversed transverse component is its negative; this is a tensor-level identity, not a vanishing-Hall theorem.
- `QuantumTheory.LinearResponse.finset_frequencyTerm_has_both_local_iterated_limits` — Finite Lehmann transition sums have equal local static-then-adiabatic and adiabatic-then-static iterated limits if ℏ is nonzero and each zero-gap transition has zero weight; this is not an unrestricted joint or thermodynamic limit.
- `QuantumTheory.LinearResponse.finiteTime_eigenbasisPhysicalSusceptibility_has_both_local_three_stage_limits` — For the finite-eigenbasis physical susceptibility, taking observation time to infinity first and then either local ordering of static frequency and adiabatic-rate removal yields the same finite Lehmann sum, conditional on static nonresonance.
- `QuantumTheory.LinearResponse.continuous_commutatorSusceptibility_of_diagonal_density` — Strong continuity of supplied unitary dynamics and an explicitly diagonal normalized density operator imply continuity of the scalar commutator response of bounded observables, without operator-norm continuity or state stationarity.
- `QuantumTheory.LinearResponse.hasAdiabaticRemovalLimit_lehmannTerm` — One Lehmann transition term admits a zero-switching-rate limit if its weight vanishes or the transition is off resonance; this explicit scalar regularity boundary does not justify interchanging infinite sums or limits.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.FiniteSCBASolution.resummedLadderVertex_charge_ward_consistency` — Finite SCBA charge-vertex Ward-consistency identity using supplied SCBA data, charge-symmetry equivariance and invertible RA ladder; not a full electromagnetic Ward–Takahashi theorem.
- `SecondQuantization.Bosonic.tsum_boltzmannWeight_eq_inv_det_one_sub_diagonal_exp` — Convergent finite-mode free-boson partition sum equals the inverse determinant of the diagonal one-particle Boltzmann kernel, assuming positive βεᵢ.
- `SecondQuantization.Fermionic.grandCanonicalPartitionFunction_eq_tprod_one_add` — Arbitrary-mode free-fermion grand partition function equals the convergent product of one-mode Fermi factors at explicit chemical potential under one-particle Gibbs summability.
- `SecondQuantization.Fermionic.grandCanonicalGibbsExpectation_sum_create_comp_annihilate` — Finite-support bounded one-body bilinear Gibbs expectation equals the Fermi–Dirac-weighted diagonal sum for arbitrary fermionic mode types under occupation-space summability.
- `SecondQuantization.Fermionic.finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization` — Finite-mode second-quantized one-body Gibbs expectation equals the Fermi–Dirac-weighted one-particle diagonal; this physical formula is not merely a representation conversion.
- `SecondQuantization.Common.grandCanonicalGibbsDensityOperator_compress_sector` — Grand-canonical density compressed to a nonempty sharp-particle-number sector equals its probability times the zero-extended canonical density; the compression is generally unnormalized.
- `SecondQuantization.Common.grandCanonicalGibbsDensityOperator_op_eq_tsum_canonical` — Completed grand-canonical density decomposes into its canonical sector mixture in operator norm, with empty sectors zero; no trace-norm convergence is claimed.
- `SecondQuantization.Common.grandCanonicalGibbsDensityOperator_expectation_eq_tsum_canonical` — Bounded-observable grand-canonical expectation is the absolutely justified probability-weighted canonical sector sum; the one concrete thermal consumer does not exhaust its scope.
- `SecondQuantization.Fermionic.twoPointDysonCoefficient_eq_sum_connectedTwoPointDysonCoefficient_mul_normalizedDysonPartitionCoeff` — Fixed-order fermionic two-point Dyson coefficient factors by Cauchy convolution into externally connected coefficients and the normalized vacuum coefficients; a substantive diagrammatic statement, not a source-functional higher-point theorem.
- `QuantumTheory.Transport.SpectralSide.sign_opposite` — canonical `[simp]` law for the retarded/advanced spectral-side involution; retaining the sign reversal provides a stable normalization rule independently of its current regulator consumer.
- `QuantumTheory.Transport.spectralParameter_im` — canonical `[simp]` evaluation of the imaginary part of a side-indexed complex spectral parameter as its signed regulator; this is the physical-to-analytic boundary even with a single compiled private consumer.
- `Combinatorics.PairingOn.transport_symm_transport` — retain public `[simp]`: canonical inverse law for transporting a pairing along an equivalence and then back along its inverse.
- `Combinatorics.SumEquiv.leftSubtypeEquiv_val` — retain public `[simp]`: canonical evaluation rule for the equivalence from the left summand to its image subtype.
- `Combinatorics.PairingOn.pairEndpointEquiv_apply` — canonical `[simp]` evaluation rule exposing the semantic endpoint-selection map of `pairEndpointEquiv`.
- `Combinatorics.Pairing.partner_sideMatching` — canonical `[simp]` characterization of the permutation extracted from a bipartite pairing: its image is exactly the right-side partner of each left position.
- `Combinatorics.Pairing.prod_pairs_eq_firstPair_mul` — general multiplicative decomposition of a product over normalized pairs into the first-pair factor and the erased-pairing product.
- `Combinatorics.Pairing.sum_eq_sum_sum_insertFirstPair` — general additive reindexing theorem decomposing a sum over larger pairings by the partner of zero and the erased smaller pairing.
- `Combinatorics.PairingOn.vertexGraph_componentBlockOn_partner` — semantic finite-subtype endpoint stating that paired legs occupy the same ambient connected-component block in the induced vertex graph.
- `Combinatorics.Pairing.eraseZeroPair_insertFirstPair` — canonical inverse law showing that erasing a freshly inserted first pair recovers the original pairing.
- `Combinatorics.PairingOn.even_card_of_partner_mem` — general parity theorem stating that any finite partner-closed subset of pairing positions has even cardinality.
- `Combinatorics.PairingOn.mem_pairs_map_iff` — canonical membership equivalence for normalized pairs under a partner-intertwining order embedding.
- `Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_blockInversionCount_modEq` — reusable transport theorem lifting pairwise modular agreement of block inversion counts to the total ordered inversion count.
- `Combinatorics.FamilySlotShuffle.cons_slotEquiv_zero` — canonical `[simp]` computation rule for the head-block coordinates of the recursive family-shuffle constructor.
- `Combinatorics.FamilySlotShuffleTo.continuous_ambientIntegrand` — general closure theorem that a finite product of continuous local integrands remains continuous after embedding into an arbitrary ambient total; this is a reusable ordered-simplex analysis API.
- `Combinatorics.FamilySlotShuffleTo.measurableLocallyBounded_ambientIntegrand` — general closure theorem that measurable locally bounded local integrands remain so after embedding into an arbitrary ambient total; it supplies the regularity input for finite-family shuffle factorization.
- `Combinatorics.FamilySlotShuffle.orderedSimplexIntegral_cons` — public recursion law identifying the ordered-simplex integral of a constructed family shuffle with the corresponding binary head-versus-tail shuffled integral.
- `intervalIntegral.orderedSimplexIntegral_const` — canonical closed-form evaluation of the ordered-simplex integral on constant integrands, giving the oriented simplex factor `β^n / n!`; retain as a mathematical endpoint even without a current code consumer.
- `intervalIntegral.hasDerivAt_orderedSimplexIntegral_succ` — fundamental-theorem-of-calculus endpoint for ordered-simplex integrals: differentiation in the upper bound exposes the outermost time coordinate; retain as core analytic API even without a current code consumer.
- `Combinatorics.SlotShuffle.sum_succ_succ` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `Combinatorics.FamilySlotShuffle.cons_slotEquiv_succ` — canonical `[simp]` computation rule for tail-block coordinates under the recursive family-shuffle constructor.
- `Combinatorics.SlotShuffle.leftSlot_consLeft_succ` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `Combinatorics.SlotShuffle.leftSlot_consLeft_zero` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `Combinatorics.SlotShuffle.rightSlot_consLeft` — canonical outer-slot decomposition rule on the ambient shuffle representation.
- `BerryGeometry.PointwiseEigenbasisData.berryConnection_diagonal_im_eq_zero` — canonical gauge-local Berry-connection fact that each diagonal connection element is real; this is a physically meaningful endpoint derived from Hermiticity, not proof routing.
- `BerryGeometry.PointwiseEigenbasisData.berryCurvature_swap` — canonical antisymmetry of pointwise Berry curvature under exchange of parameter directions.
- `BerryGeometry.PointwiseEigenbasisData.berryConnection_offDiagonal_eq` — canonical first-order perturbation formula for the off-diagonal Berry connection relating eigenvector derivatives to Hamiltonian-derivative matrix elements and level spacings.
- `BerryGeometry.PointwiseEigenbasisData.hellmannFeynman` — canonical Hellmann–Feynman theorem for the pointwise eigenbasis data.
- `BerryGeometry.PointwiseEigenbasisData.star_berryConnection` — the full band-index Berry-connection matrix is Hermitian by differentiated orthonormality; retain this physically meaningful off-diagonal statement rather than treating its single diagonal-reality consumer as proof-routing evidence.
- `BerryGeometry.PointwiseEigenbasisData.berryCurvature_eq_sum_hamiltonianDerivativeMatrixElements` — canonical pointwise force-matrix representation of Berry curvature for a nondegenerate band, with self-adjoint directional Hamiltonian derivatives explicit; the clean massive-Dirac consumer uses this general spectral identity.
- `Combinatorics.SlotShuffle.leftSlots_orderEmbOfFin` — canonical identification of the increasing enumeration of ambient left slots with the slot-shuffle embedding; it identifies the canonical support-slot enumeration in binary shuffle constructions.
- `Combinatorics.SlotShuffle.card_eq_choose` — canonical binomial-cardinality theorem for ambient order-preserving slot shuffles; it follows from the direct left-slot-set correspondence and supplies the recursive binary-shuffle equivalence.
- `LinearPMap.boundedSelfAdjointApproximation_commute` — reusable resolvent-approximation commutation theorem for arbitrary positive scales; its present private error-estimate consumer does not make the operator-theoretic statement implementation-only.
- `LinearPMap.boundedEvolution_add_generator_of_commute` — reusable factorization law for bounded evolutions generated by commuting operators; retain the general operator theorem rather than inline it into one private estimate.
- `QuantumTheory.LinearResponse.hasStaticLimit_lehmannTerm` — reusable scalar Lehmann-term continuity result at fixed nonzero switching rate.
- `QuantumTheory.LinearResponse.hasStaticLimit_lehmannTerm_zero_rate` — reusable zero-rate scalar Lehmann-term static-limit result under the explicit nonresonance/zero-weight condition.
- `QuantumTheory.Models.MassiveDirac.continuumAngularGreenIntegralOfRegulator_eq` — model-level angular-reduction identity removing the in-plane Pauli channels and producing the physical `2π` factor.
- `QuantumTheory.Transport.adiabaticFrequencyDomainSusceptibility_eq_bastinSpectralVertexSum` — physical finite-system endpoint identifying the causal susceptibility with the Kubo–Bastin spectral vertex sum at positive switching rate.
- `QuantumMechanics.SingleParticle.Continuum.realL2MultiplicationOperator1D_symmetric` — deliberate continuum-quantum-mechanics specialization of the measure-space-independent `L2Multiplication.realMultiplicationOperator_symmetric`; the named one-dimensional Lebesgue-space statement is the stable API used by Hamiltonian symmetry and self-adjointness proofs.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornSelfEnergyOfRegulator_dissipative`
  — model-level dissipativity statement for the finite-cutoff Born self-energy. It is a physical
  property of the model, not merely an intermediate step in the downstream injectivity proof.
- `ConservationLaw.localizationCorrectionCurrentFlux_smul_one` — independently useful
  charge-like specialization stating that the localization correction vanishes for a scalar
  multiple of the identity.
- `ConservationLaw.correctedChargeCurrentFlux_eq` — physical charge-current
  specialization identifying the corrected current with the local pairing `q v`.
- `Lorentzian.tendsto_spectralTailMass_zero` — model-independent analytic
  approximate-identity result for the vanishing difference of Lorentzian masses
  on any two fixed positive symmetric windows, without a nesting assumption.
- `SecondQuantization.Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData`
  — statistics-independent reindexing into dependent ordered leg data, with the factorial
  multiplicity of vertex orders.
- `Combinatorics.smul_permutationConnectedCycleSeries_eq_neg_traceLog` — canonical
  division-free statistics-independent trace-log identity for a finite kernel at arbitrary exchange
  weight, including `ζ = 0`; the nonzero diagonal endpoint is derived from this reusable
  formal-series boundary by scalar cancellation.
- `SecondQuantization.Bosonic.numberOperator_basisState` — canonical number-operator eigenvalue
  equation `N_i |n⟩ = n_i |n⟩`; this is a physical statement about the named number operator rather
  than proof-routing around `create_annihilate_basisState_same`.
- `QuantumTheory.Transport.regularizedBastinOperatorIntegrand_neg_neg` — canonical
  bilinearity/sign symmetry of the generic finite-broadening Bastin operator kernel under
  simultaneous reversal of both current vertices.
- `SecondQuantization.Fermionic.Validation.twoLevel_zeroCurrent_streda_sum_zero` — concrete
  two-level zero-current validation endpoint for the pointwise Bastin/Středa decomposition; it is
  intentionally retained as a symbolic sanity check rather than proof infrastructure.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.retardedAdvancedLadderCLM_apply` — canonical
  evaluation rule identifying the bundled retarded-advanced ladder action with the physical
  covariance insertion `C₂(Gᴿ Γ Gᴬ)`; it is the stable simplification boundary for the ladder API.
- `ConservationLaw.exists_current_eq_symmetrized_add_correction_add_invisible` —
  physics-facing representation theorem `J = J_sym + J_corr + K` with `K` invisible on exact
  differentials; it is the explicit extension-ambiguity endpoint of the corrected-current API,
  following from the kernel of precomposition with the differential.
- `QuantumMechanics.SingleParticle.Continuum.continuumRealPotentialSchrodingerHamiltonian1D_isClosed`
  — physical real-scalar-potential closedness theorem for the named continuum Hamiltonian; the
  generic complex-multiplier proof does not make the real-potential endpoint redundant.
- `SecondQuantization.Bosonic.annihilate_fockVacuum` — canonical `[simp]` vacuum identity stating that
  every bosonic annihilation operator kills the Fock vacuum.
- `SecondQuantization.Common.particleNumber_vacuum` — statistics-independent canonical `[simp]`
  statement that the occupation vacuum has zero total particle number.
- `SecondQuantization.Fermionic.annihilate_fockVacuum` — canonical `[simp]` CAR vacuum identity that
  every fermionic annihilation operator kills the Fock vacuum.
- `ContinuousLinearMap.adjointConjugate_rankOne` — canonical rank-one covariance identity under
  bounded adjoint conjugation. The current single consumer is a density-operator specialization,
  while the statement itself is general operator infrastructure.
- `Module.End.eigenspace_conj` — canonical eigenspace transport theorem under
  linear equivalence. It identifies the full eigenspace submodule, not merely the finite-dimensional
  rank consequence used downstream.
- `ContinuousLinearMap.IsTraceClass.adjointConjugate` — canonical closure of general
  trace-class membership under bounded adjoint conjugation `T ↦ U T U†`.
- `ContinuousLinearMap.IsTraceClass.trace_adjointConjugate` — canonical complex-trace invariance
  endpoint `Tr(U T U†) = Tr(T)` under `U†U = 1`, derived directly from general trace cyclicity.
- `Combinatorics.PairingOn.pairEndpoint_ne_of_normalizedPair_ne` — canonical indexed endpoint-separation
  theorem: distinct normalized pairs have distinct endpoints for arbitrary `Fin 2` endpoint choices.
  Crossing and first-pair arguments specialize the indexed theorem directly.

- `Combinatorics.permutationSum_eq_momentFromCumulant` — semantic connected-decomposition endpoint
  identifying the project-local permutation sum with the moment transform of the single-cycle
  contribution; the module explicitly reserves public declarations for this moment characterization.
- `LinearPMap.resolventApproximationEvolution_apply_hasDerivAt` — vectorwise bounded-generator
  differential equation for the named resolvent approximation, forming the strong-evolution bridge
  used by the Stone construction.
- `QuantumMechanics.SingleParticle.Continuum.inner_l2MultiplicationOperator1D_eq_integral` —
  continuum-quantum-mechanics expectation-value formula identifying a named multiplication-operator
  matrix element with its pointwise Lebesgue integral.
- `QuantumMechanics.SingleParticle.Continuum.realLInfMultiplier1D_coeFn` — continuum-vocabulary
  normalization theorem exposing the almost-everywhere representative of a bounded real multiplier;
  it is the bridge used by the probability-density layer.
- `QuantumTheory.zeroTemperatureOccupation_eq_one_of_isFilledBand` — canonical
  physical endpoint that every state of a filled band has unit zero-temperature occupation.
- `SecondQuantization.Common.ExternalInsertionDiagram.legInComponent_iff_vertex_mem` — semantic normalization
  rule for the named flattened-leg component predicate, identifying it with membership of the
  incident vertex in the corresponding component part.
- `SecondQuantization.Common.interactionPicture_zero` — canonical `[simp]` normalization that the named
  interaction-picture operator equals the original operator at zero imaginary time.
- `SecondQuantization.Fermionic.externalFieldOperator_annihilation_eq_smul` — physical evaluation rule
  for an annihilation-labelled external field under free imaginary-time evolution.
- `SecondQuantization.Fermionic.externalFieldOperator_creation_eq_smul` — physical evaluation rule for
  a creation-labelled external field under free imaginary-time evolution.
- `MeasureTheory.integral_orientedIntervalIntegrand` — canonical full-line localization theorem for an
  oriented interval integral: the indicator-difference integrand on `ℝ` integrates to Mathlib's
  oriented `intervalIntegral`. This representation is the reusable bridge that lets downstream
  energy-kernel constructions place transition-localized contributions on one common integration
  domain.
- `LinearPMap.nonrealResolvent_commute` — canonical `Commute`-packaged form of pairwise nonreal
  resolvent commutation; downstream proofs use the `Commute` combinator API directly.
- `LinearPMap.resolventApproximationEvolution_zero` — standard zero-time normalization of the named
  bounded resolvent-approximation evolution and part of its one-parameter evolution API.
- `SecondQuantization.Fermionic.timedFieldOperator_eq_smul` — canonical normal form expressing a
  time-labelled external field as its scalar imaginary-time factor times the bare field operator.
- `POVM.hasSum_inner_apply` — canonical diagonal singleton normalization from the general POVM scalar measure on countable
  outcome spaces.
- `QuantumTheory.Models.MassiveDirac.pauliGreenOperatorOfRegulator_eq_closedForm` —
  canonical closed numerator/denominator form of the arbitrary-regulator Massive Dirac Green
  operator.
- `Combinatorics.VertexDiagram.restrictComponent_reassemble` — round-trip law for component restriction after
  reassembly for arbitrary dependent leg types; the quartic equivalence is transported from the general
  component decomposition.
- `SecondQuantization.Common.ExternalInsertionDiagram.componentDiagramLeg_restrictComponent_pairing_partner` — Component-local pairing partners intertwine with ambient partners through the canonical leg inclusion.
- `SecondQuantization.Common.ExternalInsertionDiagram.externalBearingDiagram_partner` — Partner-map compatibility of the canonical external-bearing restriction and ambient pairing, for arbitrary external arity and without mutual external connectivity.
- `SecondQuantization.Common.support_dysonCoeff_basisState_subset_reachableSupport` — finite-order
  support/reachability theorem for Dyson coefficients, independently useful beyond the continuity
  proof that currently retains it.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmark_excited_eigenvector` — explicit
  upper-energy eigenvector theorem for the public two-site gapped validation benchmark.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmark_ground_eigenvector` — explicit
  lower-energy eigenvector theorem for the public two-site gapped validation benchmark.
- `SecondQuantization.Fermionic.continuous_matrixCoeff_interactionPicture_comp_dysonCoeff` — general
  finite-mode continuity theorem for matrix coefficients of an interaction-picture operator composed
  with a Dyson coefficient, stated for arbitrary interaction `V` rather than the quartic consumer.
- `Combinatorics.Pairing.insertFirstPair_eraseZeroPair` — canonical erase/insert round-trip law:
  erasing the pair containing position zero and reinserting it recovers the original pairing. It is
  the left-inverse law underlying `Pairing.equivSigma`, not merely one-use proof routing.
- `LeanCondensedMatter.Crystal.reciprocalPairing_isSymm` — canonical symmetry property of the
  normalized reciprocal pairing used to construct crystallographic reciprocal bases and lattices.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGreenLoopMatrix_apply_eq_radial_integral`
  — model-level T-matrix provenance theorem exposing the finite-cutoff radial Green-loop integral
  and its single physical momentum-measure prefactor.
- `QuantumTheory.Models.MassiveDirac.radialBastinMassWindowMargin_le_abs_gap_add_offset`
  — model-specific uniform separation bound between the mass-window margin and the shifted
  opposite-band energy denominator.
- `SecondQuantization.Fermionic.CompletedThermalLadder.completedAnticomm_operator_operator` —
  canonical completed-space CAR statement for the unified thermal ladder operator, expressing its
  anticommutator as the scalar CAR coefficient times the identity.
- `Combinatorics.transposition_wordLength_eq_sum_orbitFinpartition` — Reflection length is the sum of `|B| - 1`
  over the canonical orbit blocks.
- `Combinatorics.transposition_wordLength_mod_two` — The parity of reflection length agrees with the parity of
  `cycleType.sum + cycleType.card`.
- `Combinatorics.not_orientedCrosses_self` — canonical irreflexivity fact for the pairing-crossing
  relation: a normalized pair never crosses itself.
- `Combinatorics.singleCycleContribution_factor_exchangeWeight` — A connected
  permutation on `S` carries the common exchange factor `ζ ^ (|S| - 1)`, factored from the
  exchange-weight-one connected contribution.
- `Combinatorics.sum_singleCycleContribution_assignments_eq_factorial_mul_trace` — canonical trace
  bridge identifying the assignment sum of connected single-cycle contributions with
  `ζ^(m-1) (m-1)! tr(K^m)` for positive label count.
- `Equiv.Perm.isCycleOn_univ_iff_cycleType_eq_singleton_card` — On a nontrivial finite type, a
  permutation is a single orbit on the whole type exactly when its cycle type is the singleton
  containing the ambient cardinality.
- `QuantumMechanics.SingleParticle.Continuum.minimallyCoupledSchrodingerRhsValue1D_eq_expanded` —
  Explicit physical expansion of the minimally coupled Schrödinger right-hand side.
- `QuantumMechanics.SingleParticle.Continuum.probabilityDensityTimeDerivativeValue_eq_coordinates` —
  Coordinate expansion of the probability-density time derivative.
- `QuantumTheory.finiteDimensional_of_gibbsOp_isCompact` — bounded-Gibbs obstruction theorem:
  compactness of the invertible Gibbs exponential forces finite dimensionality, documenting why the
  bounded Gibbs API is explicitly finite-dimensional.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.star_averagedGreenOfRegulator` — Adjointing the
  exact finite disorder-averaged Green operator reverses the signed regulator.
- `QuantumTheory.Models.MassiveDirac.bandProjectorOperator_ne_zero` — Every band projector
  is a nonzero bounded operator.
- `QuantumTheory.Models.MassiveDirac.continuumBornDampingScale_eq_selfEnergyPrefactor` —
  The damping scale is exactly the physical-momentum prefactor already extracted from the Born
  self-energy.
- `QuantumTheory.Models.MassiveDirac.continuumBornPauliGreenDenominator_retarded_mul_advanced_radial_eq` —
  The radial Cartesian Born denominators multiply to the canonical real weak-Born RA product.
- `QuantumTheory.Models.MassiveDirac.finiteBroadeningSameSide_integrable_and_integral_eq_endpoint` —
  The finite-broadening bare-source same-side radial integrand is integrable and evaluates to the
  canonical endpoint.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonHallRetardedAdvancedDressedSurfaceRadialIntegrand_eq_denominatorForm` —
  The ordered `xy` radial Hall-surface integrand is the measured-`x`, source-`y` Středa radial
  response in explicit common RA Born-Dyson denominator form.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceRadialCoefficient_x_eq_denominatorForm` —
  The ordered `xx` finite-`η` dressed Středa angular coefficient in explicit denominator form.
- `QuantumTheory.Models.MassiveDirac.norm_targetCenteredInterbandBastinPairIntegral_radial_le` —
  Uniform norm bound for the complete target-centered interband Bastin pair on the radial axis.
- `QuantumTheory.Models.MassiveDirac.radius_lt_abs_interbandEnergyGap_of_lt_two_mul_abs_mass` —
  A pole window narrower than the mass gap is valid simultaneously at every momentum.
- `QuantumTheory.Models.MassiveDirac.star_pauliGreenOperatorOfRegulator` — Adjointing the
  explicit Pauli Green operator reverses the signed regulator.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_y_div_disorder_zero` —
  The transverse component of the zero-broadening dressed-current vector carries the same first
  nonvanishing weak-disorder coefficient as the transverse ladder action.
- `QuantumTheory.Models.MassiveDirac.zeroTemperatureOccupiedBerryWeightCutoff_eq` — The
  canonical occupation-derived finite-cutoff response keeps the single-cone regulator term explicit,
  including the massless endpoint where both sides vanish.
- `Real.tendsto_integral_radialQuadraticLorentzian_atTop` — For nonzero radial
  scale and positive width, the radial quadratic Lorentzian integral converges as the upper cutoff
  tends to `+∞`.
- `SecondQuantization.Common.prod_componentParts_eq_external_mul_prod_vacuum` — For any finite external/internal graph with mutually connected external vertices, a commutative-monoid product over component weights splits into the anchor component and the vacuum components, independent of the diagram representation.
- `SecondQuantization.Common.ExternalInsertionDiagram.componentMixedPosition_strictMono` —
  The general component-local mixed-position embedding preserves endpoint order, and hence
  normalized-pair crossing relations under the generic pairing embedding laws.
- `SecondQuantization.Common.ExternalInsertionDiagram.pairingInMixedOrder_partner_componentMixedPosition` —
  The component-local and ambient mixed partner maps intertwine for arbitrary external arity.
- `SecondQuantization.Common.externalInsertionStandardToMixedAtomicPositionEquiv_eq_of_orderSignature_eq` —
  The whole canonical mixed-position permutation is constant on each strict-comparison chamber,
  including equal-time ties. This is the common input to chamberwise pairing and weight locality.
- `SecondQuantization.Common.continuousDiagonalEvolution_comp_neg` — canonical right-inverse law for the transported finite-dimensional free evolution; it complements the used left-inverse rule and preserves the symmetric evolution API.
- `SecondQuantization.Common.operatorIntervalIntegral_add` — additive linearity of coefficientwise finite-dimensional operator integration under the explicit matrix-coefficient integrability hypotheses; retain as a reusable integration law.
- `SecondQuantization.Common.operatorIntervalIntegral_smul` — scalar-linearity of coefficientwise finite-dimensional operator integration, independent of the current call sites; retain as part of the integration API.
- `SecondQuantization.Common.comp_operatorIntervalIntegral` — Left-composition with a fixed operator
  commutes with `operatorIntervalIntegral`: `L ∘ (∫ F) = ∫ (L ∘ F)`, given interval-integrability of
  every matrix coefficient `F` contributes.
- `SecondQuantization.Common.finiteGibbsExpectation_operatorIntervalIntegral` — The canonical finite
  Gibbs expectation commutes with coefficientwise finite operator integration.
- `Finsupp.finiteSupportIntervalIntegral_apply` — If every vector in the family is
  supported in `S`, the finite reconstruction agrees with the coordinatewise interval integral at
  every index.
- `Finsupp.support_finiteSupportIntervalIntegral_subset` — Coordinatewise
  reconstruction cannot create support outside the supplied finite set.
- `SecondQuantization.Common.support_interactionPicture_apply_subset_reachableSupport_succ` —
  Applying an interaction-picture insertion to a vector supported at one reachable order produces
  only configurations reachable at the next order.
- `SecondQuantization.Common.externalInsertionLegCongr_symm` — The inverse relabeling of legs is the relabeling along the inverse for arbitrary external arity.
- `SecondQuantization.Fermionic.AlgebraicFock.create_comp_add_swap` — Two smeared creation operators
  satisfy the creation-creation CAR.
- `SecondQuantization.Fermionic.ExternalInsertionWickDiagram.dysonFixedTimeAmplitude_eq_external_mul_prod_vacuum` —
  At arbitrary time assignments, if all external vertices are in one component, the signed
  amplitude factors into the standalone external component amplitude and the standalone vacuum
  component amplitudes. Includes the two-external case without a strict-time assumption.
- `SecondQuantization.Fermionic.annihilate_comp_self` — `cᵢ cᵢ = 0`: the same-mode consequence of
  `{cᵢ, cᵢ} = 0`.
- `SecondQuantization.Common.ExternalInsertionDiagram.sum_eq_sum_externalSupportFiber` — The finite diagram sum decomposes by the actual external-support slot fibers, with vacuum-free external pieces and complementary quartic vacuum pieces, for arbitrary external arity.
- `SecondQuantization.Common.ExternalInsertionDiagram.sum_leftSlotSet_standardizedSupportFiber` — Fixed-cardinality external-support fibers can be reindexed by standardized external and vacuum data.
- `SecondQuantization.Fermionic.externalInsertionSupport_dysonFactor_eq_standardizedAmplitude` — The local external-support factor is the standalone Dyson amplitude on the consecutive support slots.
- `SecondQuantization.Fermionic.externalInsertionOfSlotSplit_dysonFixedTimeAmplitude_eq_standalone_mul_vacuum` — The full Dyson-signed amplitude factors into the standalone external-support amplitude and the ordered complementary vacuum factor on strictly antitone vacuum chambers.
- `SecondQuantization.Fermionic.externalInsertionVacuumDysonFactor_eq_shuffleOrderedData` — The complementary vacuum factor agrees with the ordered vacuum data of the support shuffle.
- `LinearMap.bondOperator_swap` — canonical
  orientation-reversal law for the one-particle bond-current operator.
- `LinearMap.lie_matrixUnit_self` —
  one-particle local continuity identity expressing the hopping/projector commutator as the finite
  outgoing bond-operator sum.
- `LinearMap.map_chargeContinuity` — local continuity in any complex-linear Lie realization, including algebraic and bounded second quantization, without a finite site type.
- `SecondQuantization.Fermionic.eigenbasisGibbsEnergyExpectation_fermionEnergy_eq_sum_fermiDirac` — canonical
  finite free-fermion mean-energy identity `⟨E⟩ = ∑ᵢ εᵢ fᵢ`; its current single consumer is the
  entropy endpoint, but the thermodynamic statement is independently meaningful.
- `SecondQuantization.Fermionic.vonNeumannEntropy_finiteGrandCanonicalGibbs_toReal_eq_sum_fermiDirac`
  — finite full-Fock grand-canonical Gibbs entropy at explicit chemical potential, expressed
  as a sum of binary Fermi–Dirac mode entropies using the generic pure-point density state.
- `ContinuousLinearMap.IsTraceClass.traceNorm_nonneg` — Canonical nonnegativity of the trace norm of a general trace-class operator. Although its proof reuses Hilbert–Schmidt norm-square, the trace-norm invariant deserves its own operator-facing API.
- `ContinuousLinearMap.innerHS_eq_of_isHilbertSchmidt` — Hilbert-basis independence of the Hilbert–Schmidt inner product, independently meaningful even when its current consumer is the private basis-independence proof for trace.
- `LinearPMap.mem_compOnNaturalDomain_domain_iff` — Canonical operator-product domain-membership statement. It exposes the standard product domain directly through the composition, without an independent domain definition.
- `SecondQuantization.Common.ExternalInsertionDiagram.componentMixedPositionShuffle_slotEquiv_apply` — Canonical `[simp]` evaluation of the component mixed-position shuffle. Its proof connects the family shuffle to the component-position API and fixes the normal form used by crossing parity.
- `ContinuousLinearMap.IsTraceClass.norm_trace_le_traceNorm` — Fundamental trace-ideal inequality `‖Tr T‖ ≤ ‖T‖₁`, valid for general trace-class bounded operators; retain as an independently useful analytic bound.
- `ContinuousLinearMap.IsTraceClass.traceNorm_comp_right_le` — The trace norm is bounded under composition with an arbitrary bounded right factor; this is the trace-ideal inequality rather than a consumer-specific estimate.
- `LinearPMap.compOnNaturalDomain_apply` — Canonical evaluation rule for partial-map composition on its natural domain. The equation expresses the public composition API even when its proof is definitional.
- `SecondQuantization.Bosonic.completedAnnihilate_comp_algebraicCore` — Compatibility of completed bosonic annihilation with the finite-support algebraic core, an independent domain-and-operator bridge.
- `SecondQuantization.Bosonic.completedCreate_comp_algebraicCore` — Compatibility of completed bosonic creation with the finite-support algebraic core; keep separate from annihilation because its weighted domain differs.
- `SecondQuantization.Common.ExternalInsertionDiagram.hasNoVacuumComponent_externalBearingDiagram` — External-bearing restriction removes purely vacuum components without requiring different external insertions to be connected; it is the structural guarantee of the slot-split API.
- `SecondQuantization.Common.continuousInteractionPicture_eq_conj` — Canonical conjugation formula connecting the interaction picture to transported continuous free evolution; it states the operator-level semantics of the construction.
- `SecondQuantization.Common.continuousOperatorIntervalIntegral_eq` — Identifies the coefficientwise algebraic interval integral with the Bochner interval integral of its continuous-operator realization; this is a reusable analytic bridge.
- `SecondQuantization.Common.hasFPowerSeriesAt_analyticDysonPartitionFunction` — The actual finite-configuration interacting Dyson partition function has the prescribed Taylor expansion at zero coupling, serving as a stable analytic endpoint for logarithmic derivatives.
- `SecondQuantization.Common.measurableSet_externalInsertionOrderSignatureFiber` — Borel measurability of each external-insertion order chamber, an independently meaningful regularity statement for chamberwise integration.
- `SecondQuantization.Fermionic.matrixCoeff_annihilate` — Occupation-basis matrix-element formula, including the fermionic sign and the removal-support condition; the matrix-coefficient presentation is a physical operator API.
- `SecondQuantization.Fermionic.matrixCoeff_create` — Occupation-basis matrix-element formula for fermionic creation, including its Pauli-exclusion branch and sign; retain alongside the annihilation formula.
- `QuantumTheory.Transport.continuous_resolvent_spectralParameterOfRegulator_energy` — Continuity of the self-adjoint resolvent along the real-energy axis at fixed nonzero signed regulator, a reusable spectral regularity result.
- `SecondQuantization.Fermionic.ExternalInsertionWickDiagram.relativeComponentShuffleSign_mul_mixedPairingValue_eq_componentExternalOrderSign_mul_prod_components` — Fermionic pairing-level factorization of the relative shuffle sign and mixed contraction values into the external-component sign and component products, without conflating it with the full amplitude.
- `SecondQuantization.Common.ExternalInsertionDiagram.relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components` — Permutation-sign factorization relating the relative shuffle, global mixed-time order, and component-local orders; retain as the independent sign bridge.
- `PowerSeries.coeff_one_logOf` — The first coefficient of the formal logarithm of a normalized complex power series equals its first original coefficient; retain as a general power-series identity.
- `Combinatorics.PairingOn.isSplit_inr` — intrinsic closure of the right part of a split pairing, derived from the left-closure definition and the involutive partner map; retain this symmetric mathematical consequence as an independently usable split-pairing fact.
- `Combinatorics.singleCycleContribution_univ_eq_sum_isCycleOn` — intrinsic finite-permutation formula identifying the connected contribution on the full index set with the sum over full cycles. Retain the combinatorial identity independently of its current private assignment-to-trace bridge.
- `BerryGeometry.projectorCurvatureComplex_isSelfAdjoint` — pointwise reality of the projector-curvature trace for self-adjoint arguments, independent of periodicity or idempotence; the periodic Bloch curvature specializes this identity.
- `SecondQuantization.Common.ExternalInsertionDiagram.slotCongr_pairing_partner` — Exact pairing-partner compatibility under interaction-slot relabeling, including two-point diagrams.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary_ne_zero` — reusable fixed-cutoff RA boundary nonvanishing criterion under explicit metallic, disorder, cutoff, and renormalization assumptions. Its current private limit-proof consumer needs precisely this denominator condition.
- `QuantumTheory.Models.MassiveDirac.star_finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary` — canonical complex-conjugation symmetry exchanging retarded and advanced Born–Dyson denominator boundaries; this model-level spectral-side identity is meaningful independently of its single private algebraic consumer.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_broadening_zero_of_boundary_denominator_nonzero` — general fixed-cutoff current-rung integral convergence theorem assuming only boundary denominator nonvanishing along the radial interval, without the stronger model-specific renormalization bound. Retain the reusable weaker-hypothesis limit boundary.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand_broadening_zero` — pointwise positive-broadening limit of the radial current-rung integrand, with denominator nonvanishing supplied explicitly; it is a meaningful analytic premise for dominated-convergence arguments rather than a private proof alias.
- `QuantumTheory.Models.MassiveDirac.inPlanePauliVertexCLM_injective` — faithful representation of the in-plane Pauli coefficient vector as a bounded operator; retains uniqueness of the two coefficients independently of downstream proof use.
- `QuantumTheory.Models.MassiveDirac.continuumBornAngularRetardedAdvancedPauliXIntegral_eq` — exact full-angle closure of the Born-dressed source-`x` retarded-advanced Green-product rung in the in-plane Pauli span.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonAngularRetardedAdvancedInPlaneRungAction_eq` — exact full-angle Born-Dyson rung action on an arbitrary in-plane vertex, connecting the microscopic operator integral to the canonical two-component ladder algebra.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_eq_rotatedResummed` — physical fixed-point identification of the source-indexed current insertion under ladder regularity, connecting the explicit rotated solution to generic resummation.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator_broadening_zero_of_boundary_realRenormalization_lt_one` — fixed-disorder zero-broadening limit of the full dressed current operator for either in-plane source direction; retain this independently useful response boundary.
- `Finpartition.bind_restrict_eq_of_le` — canonical reconstruction law for a refinement: restricting it to each block of a coarser partition and binding those restrictions recovers the original refinement. This is the left-inverse proof underlying `refinementsOrderIsoFiberPartitions`, even when compiled consumers report zero.
- `Finpartition.replicaPolynomial_eval_nat_eq_sum_labelings` — combinatorial interpretation of replica-polynomial evaluation at a natural replica count as independently labelled partition blocks. It connects the formal replica variable to actual finite labelings, not just a proof transformation.
- `Finpartition.partitionProduct_eq_mul_of_isIndependentAcross` — general factorization of partition-product weights across independent disjoint regions. It is an independent multiplicative identity useful before taking cumulants.
- `Finpartition.cumulantFromMoment_eq_zero_of_isIndependentAcross` — canonical vanishing of mixed connected cumulants for a union of two nonempty independent regions; the physically meaningful independence endpoint specializes the more general straddling-set result.
- `Combinatorics.pairingSum_eq_permutationSum_of_inl_vanishing` — the central exchange-statistics bridge from crossing-weighted perfect pairings to a cycle-weighted permutation sum under the left-pair selection rule and `ζ² = 1`. The module explicitly identifies this as its canonical public theorem.
- `ConservationLaw.FluxBalanceLaw.evolution_eq_source_of_differential_eq_zero` — A localized quantity whose differential test vanishes evolves only through the explicit source term; this general balance-law criterion includes nonconserved quantities without assuming a local source-free current.
- `Finsupp.lie_diagonalOperator_eq_bondSum` — The commutator with an arbitrary diagonal test is the half-sum of test differences times oriented bond operators; the geometric current follows by evaluating the source-free charge balance on position tests.
- `QuantumTheory.LinearResponse.evolveDensityOperator_eq_self_of_commute_hamiltonian` — A density operator commuting with the bounded free Hamiltonian is stationary under its Schrödinger evolution, without requiring a Gibbs state.
- `QuantumTheory.LinearResponse.expectation_evolveDensityOperator_eq_of_commute_hamiltonian` — Conservation of the complex density-state expectation of any bounded operator commuting with the bounded free Hamiltonian, not just its energy.
- `QuantumTheory.Transport.displacementConductivity_eq` — The normalized derivative response of any bounded displacement equals minus the displacement/source susceptibility per volume at positive switching rate in a stationary state.
- `QuantumTheory.Transport.displacementConductivity_eq_finiteLehmannTable` — The same conductivity evaluates through the displacement/charge Lehmann table without a separate contact table.
- `SecondQuantization.Fermionic.Lattice.boundedDirectionalCurrent_eq_bondSum` — The canonical position-commutator current equals the geometric bond sum without translation invariance or a continuum velocity identification.
- `SecondQuantization.Fermionic.Lattice.boundedDirectionalCurrent_siteCovariance` — Geometric charge-current covariance under an affine site permutation preserving hopping amplitudes and a supplied matrix-unit relabeling map; the measured direction transforms by pullback.
- `SecondQuantization.Fermionic.Lattice.boundedMixedDirectionalContact_siteCovariance` — Mixed geometric Peierls contact covariance under the same hopping-preserving affine site permutation and matrix-unit relabeling, with pullback in both directions.
- `SecondQuantization.Fermionic.Lattice.boundedMixedDirectionalContact_swap` — Symmetry of the mixed geometric Peierls contact under exchange of measured and source directions; this does not assert Onsager reciprocity for the full conductivity.
- `SecondQuantization.Fermionic.Lattice.isSelfAdjoint_boundedDirectionalCurrent` — Hermitian hopping amplitudes and real charge and time-scale parameters make the finite geometric current self-adjoint.
- `SecondQuantization.Fermionic.Lattice.hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_zero` — The algebraic derivative of the finite geometric Peierls Hamiltonian at zero source is minus the directional current, fixing the source sign without claiming an additional analytic response theorem.
- `HasAlgebraicDerivAt.lie_const` — Algebraic differentiation commutes with taking a Lie bracket with a fixed right argument; the Peierls contact variation follows by composing this rule with constant scalar multiplication.
- `SecondQuantization.Fermionic.Lattice.hasAlgebraicDerivAt_boundedMixedDirectionalPeierlsCurrent_zero` — The algebraic derivative of a measured geometric Peierls current along an independently chosen source direction is the mixed contact at zero source; no restriction to equal directions is required.
- `ConservationLaw.FluxBalanceLaw.evolution_eq_zero_of_differential_eq_zero_of_source_eq_zero` — physical conservation criterion: a test configuration annihilated by the differential and source has zero localized evolution. The compact proof uses intrinsic transport factorization without choosing an extension current.
- `Fredholm.diagonalDet_reindex` — canonical invariance of the diagonal Fredholm determinant under an arbitrary equivalence of coefficient indices, expressing independence of enumeration in the infinite-product definition.
- `Fredholm.diagonalDet_eq_finsetProd` — finite-support reduction of the diagonal Fredholm determinant even when the ambient index type is infinite; this is distinct from the finite-index-type formula.
- `Fredholm.diagonalDet_eq_det_one_add_diagonalOp` — canonical finite-dimensional consistency theorem identifying the diagonal Fredholm determinant with the ordinary determinant of `1 + diagonalOp`.
- `HilbertBasis.one_add_diagonalOp_has_nonzero_kernel_vector_of_diagonalDet_eq_zero` — spectral consequence of determinant vanishing: for an absolutely summable diagonal perturbation, `1 + diagonalOp` has a nonzero kernel vector. Retain as the Fredholm criterion endpoint.
- `PowerSeries.replicaCoeffPolynomial_eval_nat` — finite-replica interpretation of the fixed-order replica polynomial as the factorial-normalized coefficient of `Z ^ n`; this bridges the formal replica variable with actual integer powers.
- `QuantumTheory.LinearResponse.expectation_hamiltonian_evolveDensityOperator` — complex density-state Hamiltonian expectation conservation; the density-state presentation is an independently useful endpoint of the general commutation law.
- `Models.Heisenberg.excitationHamiltonian_isPositive` — physical positivity of the exchange excitation Hamiltonian at nonnegative coupling; retain the order-theoretic stability endpoint even without a compiled consumer.
- `Models.Heisenberg.hamiltonian_eq_spinSum` — equivalence between the exchange representation and the dimensionful spin-product Hamiltonian under nonzero ℏ; retain the modeling bridge even without a compiled consumer.
- `Models.Heisenberg.hamiltonian_isSelfAdjoint` — self-adjointness of the finite spin-ring Hamiltonian; this is the canonical operator statement, with its one-use symmetry proof inlined rather than published separately.
- `Models.Heisenberg.hamiltonian_polarized` — the fully polarized state is an eigenvector of the exchange Hamiltonian with the specified ground-state energy; retain the physical benchmark.
- `Models.Heisenberg.hamiltonian_eq_excitation_add_ground` — the exact decomposition into excitation Hamiltonian and polarized ground-state energy; this is an independent normalization identity, not merely a proof helper.
- `Models.Heisenberg.excitationHamiltonian_oneMagnonKet` — the concrete nearest-neighbor one-magnon action of the excitation Hamiltonian; retain this lattice dynamics statement independently of its embedding consumer.
- `Models.Heisenberg.excitationHamiltonian_comp_oneMagnonEmbedding` — the exact intertwining of the excitation Hamiltonian with the one-magnon discrete Laplacian; retain the invariant-subspace statement despite a single Fourier-mode consumer.
- `Models.Heisenberg.excitationHamiltonian_fourierMode` — Exact one-magnon Fourier eigenstate of the full spin-1/2 ferromagnetic ring for N ≥ 3, obtained through the isometric one-magnon embedding; retain the physical dispersion endpoint, not just the lattice intertwinement.
- `Models.Heisenberg.tendsto_dispersion_div_sq` — Long-wavelength quadratic magnon dispersion: the continuous finite-ring dispersion expression obeys E(k)/k² → J a² as k → 0 through nonzero k for any real parameter a; it does not establish a thermodynamic or infinite-volume spin-state limit.
- `Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_eq_sum_fourier` — Exact Fourier-mode number-operator diagonalization of the quadratic ring Hamiltonian on unrestricted algebraic bosonic Fock space; this is an approximation-model identity, not equality with the full spin Hamiltonian.
- `Models.Heisenberg.QuadraticMagnon.excitationHamiltonian_oneParticle_fourierBasis` — One-boson Fourier eigenstate and dispersion of the quadratic magnon Hamiltonian, following from the canonical one-particle embedding; independently useful for comparison with the exact one-magnon spin sector.
- `Models.Heisenberg.QuadraticMagnon.comm_fourier_annihilate_create` — Canonical mixed bosonic CCR of the normalized magnon Fourier creation/annihilation fields, with orthogonal mode labels and the algebraic-Fock-domain interpretation explicit.
- `Models.Heisenberg.QuadraticMagnon.sum_transverseReplacedBond` — Physical ring-bond identity separating the quadratic magnon Hamiltonian from its longitudinal density-density remainder after replacing transverse HP square-root factors; the replacement itself carries no controlled error estimate.
- `Models.HolsteinPrimakoff.spinRepresentation_intertwines` — Intertwining of the exact local Holstein–Primakoff spin algebra with the finite spin-state representation on the simultaneous occupation-capped algebraic sector; this is linear, not a completed-Fock isometry.
- `Models.HolsteinPrimakoff.commute_spinRepresentation_of_ne` — Distinct-site local spin-algebra actions commute after transport to the finite spin-state representation, a model-level locality result beyond the individual spin-generator commutators.
- `Models.HolsteinPrimakoff.comm_spinPlus_spinMinus` — Physical-sector exact Holstein–Primakoff SU(2) relation [S⁺,S⁻] = 2ℏ Sᶻ; the occupation cap is essential, and the statement does not assert unrestricted bosonic commutators.
- `Models.HolsteinPrimakoff.comm_spinZ_spinPlus` — Exact Holstein–Primakoff [Sᶻ,S⁺] = ℏ S⁺ operator relation in its algebraic representation; retain the named spin-raising commutator as physical spin algebra.
- `Models.HolsteinPrimakoff.comm_spinZ_spinMinus` — Exact Holstein–Primakoff [Sᶻ,S⁻] = −ℏ S⁻ operator relation in its algebraic representation; retain the lowering counterpart of the spin commutator.
- `ZMod.cyclicLaplacianEigenvalue_pos` — Strict positivity of every nonzero cyclic-Laplacian Fourier excitation energy at positive coupling; records the finite-ring one-magnon spectrum's nonzero-mode stability rather than a continuum magnon gap.
- `QuantumTheory.Models.MassiveDirac.energySq_neg_momentum` — canonical `[simp]` invariance of the quadratic Dirac dispersion under simultaneous momentum reversal, reused by propagator calculations.
- `QuantumTheory.TwoBand.bandSign_lower` — canonical `[simp]` constructor evaluation of the lower-band energy sign; terminal status reflects the normal-form role, not dead API.
- `QuantumTheory.TwoBand.bandSign_upper` — canonical `[simp]` constructor evaluation of the upper-band energy sign; terminal status reflects the normal-form role, not dead API.
- `QuantumTheory.TwoBand.oppositeBand_lower` — canonical `[simp]` evaluation of band interchange on the lower band, providing the shared two-band normalization.
- `QuantumTheory.TwoBand.oppositeBand_upper` — canonical `[simp]` evaluation of band interchange on the upper band, providing the shared two-band normalization.
- `QuantumTheory.Models.RashbaExchange.conventionalSpinCurrentMatrix_eq` — For arbitrary polarization, the conventional Rashba spin current splits into the drift spin current and a scalar spin-orbit term. This is not a proper-current identification.
- `QuantumTheory.Models.RashbaExchange.rashbaSpinChargePointChannel_retardedKernel_eq` — The scalar part drops out of the retarded commutator, leaving the drift coefficient times the spin/charge kernel. This is a single momentum-sector identity, not a bulk spin Hall cancellation.
- `QuantumTheory.Models.RashbaExchange.no_pointwise_rashba_position_of_nonzero_parabolic_velocity` — Trace obstruction to a pointwise two-by-two position matrix realizing the Rashba velocity by a Hamiltonian commutator whenever the parabolic velocity is nonzero; does not exclude momentum-mixing or spatial position operators.
- `QuantumTheory.ConservationLaw.map_dipoleDerivative_origin_invariant_iff` — A linear measurement of the dipole derivative is independent of the coordinate origin exactly when that measurement annihilates the source. This distinguishes a vanishing torque response from operator conservation.
- `QuantumTheory.LinearResponse.retardedSusceptibility_dipoleDerivative_eq_transport_add_sourceMoment` — Dipole-derivative retarded response splits into transport and source-moment response (torque dipole for angular momentum) under any complex-linear observable realization; substituting a separate velocity requires an explicit equality. Contact variation is not included.
- `SecondQuantization.Fermionic.Lattice.boundedMixedDirectionalContact_eq_bondSum` — The bounded lift of `LinearMap.oneParticleMixedTestContact_eq_bondSum`; the canonical double-commutator contact equals the geometric mixed Peierls bond sum.
- `SecondQuantization.Fermionic.Transport.boundedChargeResponseData_eq_properCurrent` — The scalar one-body charge specialization of the common proper-current channel agrees with all three original geometric bond-sum response data fields, including the unit-source contact.
- `QuantumTheory.Models.RashbaExchange.trace_bandProjector` — canonical `[simp]` trace-one rule for each Pauli-form band projector, independently useful even when no compiled consumer remains.
- `QuantumTheory.Models.RashbaExchange.bandEnergy_injective` — nondegeneracy of the two Rashba-exchange bands when the spin-orbit energy is nonzero; this physical spectral endpoint is meaningful without an in-repository consumer.
- `QuantumTheory.Models.RashbaExchange.hamiltonian_mul_bandProjector` — the band projector is an eigenspace projector for the model Hamiltonian away from degeneracy; keep this matrix-level spectral relation.
- `QuantumTheory.Models.RashbaExchange.bandProjector_completeOrthogonalIdempotents` — completeness and orthogonal idempotency of the two band projectors under nonzero splitting; retain the model's algebraic spectral decomposition.

- `Combinatorics.even_card_of_fixedPointFreeInvolution` — reusable finite-type cardinality parity theorem for a fixed-point-free involution; the normalized-endpoint proof uses an auxiliary finite linear order, while the public statement is independent of ordering and graph theory.
- `Combinatorics.PairingOn.even_card` — canonical cardinality property of the public perfect-pairing abstraction. Inline expansion at its current consumer would expose the underlying involutive permutation and fixed-point-freeness assumptions instead of stating the result at the pairing boundary.
- `Combinatorics.SumEquiv.rightImage_eq_sdiff_leftImage` — finite-set complement identity for the two images of a sum equivalence. Although it currently serves a slot-shuffle cardinality argument, the result is independent of slot shuffles and is the natural set-level companion of `mem_rightImage_iff_not_mem_leftImage`.
- `Combinatorics.finset_sum_offDiag_modEq_of_pair_add_modEq_of_order` — generic oriented-pair modular-congruence theorem over arbitrary finite sets and injective order keys; its geometric-crossing consumer is a specialization, not a reason to inline the order-selection argument into pairing geometry.
- `Combinatorics.finset_sum_sum_eq_sum_diag_add_sum_offDiag` — exact diagonal/off-diagonal decomposition of a finite double sum in any additive commutative monoid; modular cancellation follows by combining this identity with the generic off-diagonal congruence theorem.

- `List.eraseIdx_ofFn_eq_ofFn_succAbove` — general list/finite-index identity equating erasure from `List.ofFn` with restriction through `Fin.succAbove`. Its induction proof supports the later sum-reindexing theorem without making that theorem's interface list-implementation-specific.
- `Finpartition.pow_card_eq_prod_parts` — general cardinality-exponent factorization across finite-partition blocks in a commutative monoid. Keep it independent of the current diagram vertex-product specialization.
- `Combinatorics.SumEquiv.rightSubtypeEquiv_val` — canonical `[simp]` evaluation of the right image-subtype equivalence, symmetric to the already reviewed left-side rule and independent of the present pairing-split consumer.
- `Equiv.Perm.sign_sigmaCongrRight` — general sign formula for permutations on a finite dependent sum; the arbitrary dependent fibers are a genuine extension of the homogeneous product law, not diagram-specific sign routing.
- `Combinatorics.PairingOn.exists_normalizedPairEmbedding_eq_of_firstEndpoint` — image characterization of the canonical normalized-pair embedding under partner-preserving order embeddings. Keep the useful existence law at the generic pairing boundary rather than inline its reconstruction into a two-point diagram proof.
- `Combinatorics.FiniteIndex.blockMap_strictMono` — strict monotonicity of a flat block map induced by a strictly increasing block-index map. Retain the generic order theorem independently of its current slot-order consumer.
- `Combinatorics.FiniteIndex.blockEquiv_symm_lt_symm_iff_snd_lt_of_fst_eq` — canonical same-block order characterization under the flattened block equivalence; exposing the local-index order directly avoids reopening the general lexicographic proof at the sole consumer.
- `Combinatorics.sign_relative_binarySplittings_eq_inversionCounts` — explicit binary-splitting sign formula specialized from the general family-shuffle sign theorem; retain the mathematical two-sector inversion-count interface without publishing its private Bool-indexed construction.
- `List.idxOf_flatMap_block_lt_uniform` — generic uniformity of comparisons with an outside element across one block of a duplicate-free flattened list. The inductive ordering argument is reusable outside the present mixed-event proof.
- `Finpartition.card_partitions_with_card_parts_eq_stirlingSecond` — canonical enumerative endpoint counting finite set partitions with exactly `k` blocks by the second-kind Stirling number; its lack of additional external consumers does not make the enumeration a proof helper.
- `Finpartition.card_coarsenings_with_card_parts_eq_stirlingSecond` — count of `k`-block coarsenings of an existing finite partition, obtained by transporting to a partition of its block set; retain this distinct relative-enumeration theorem.
- `SimpleGraph.reachable_sum_inr_iff` — general reflection and preservation of reachability in the right summand of a graph disjoint union. The no-cross-summand walk proof is substantive generic graph infrastructure, not diagram-specific.

- `Finpartition.card_parts_coarseningsOrderIsoBlockPartitions` — cardinality preservation under the equivalence from coarsenings to partitions of the original block set; it is the reusable enumeration boundary used by the Stirling count of coarsenings.
- `Finpartition.mu_to_top_eq_mu_bot_top_parts` — partition-lattice Möbius value from a partition to the top expressed as the bottom-to-top Möbius value on its blocks. Retain this canonical reduction, independently of the explicit factorial formula that consumes it.
- `Finpartition.sum_partitionProduct_momentFromCumulant_partsCard_eq` — reindexing theorem for products of moments across partitions with exactly `k` outer blocks, with the coarsening multiplicity given by Stirling numbers; it links finite-set cumulants to replica coefficients.
- `Finpartition.replicaPolynomial_eq_sum_descPochhammer_stirling` — canonical falling-factorial expansion of the replica polynomial grouped by block count. Retain the final coefficient identity consumed by the formal power-series replica bridge, without committing to public status for its internal intermediate expansion.
- `Finpartition.partitionProduct_restrict_eq_prod_inf` — general product-restriction identity with explicit empty-block normalization `m ⊥ = 1`; it is a finite-partition algebra law that does not depend on the separate independence predicate.
- `Finpartition.cumulantFromMoment_eq_zero_of_straddles` — general independence endpoint: mixed cumulants vanish for any subset straddling both regions, not only their total union; retain the stronger domain theorem despite its current single special-case consumer.

- `Finpartition.momentFromCumulant_eq_sum` — standard partition-sum formula for the ordinary moment, defined as the unit-weight specialization of the common weighted transform.
- `Finpartition.restrict_bind_eq` — reconstruction law showing that restricting a blockwise refinement to an original block recovers its chosen partition; a core inverse property of the finite-partition bind/restrict interface.
- `Finpartition.restrict_self_part_eq_top` — canonical identity that restricting a partition to one of its own blocks yields the indiscrete partition of that block; retain the general refinement and Möbius boundary rather than duplicate the restriction proof downstream.
- `Finpartition.replicaPolynomial_coeff_one` — canonical replica-method coefficient theorem: on nonempty support, the coefficient linear in the replica count is exactly the one-block weight. It is independently used by formal-series and diagrammatic replica endpoints.
- `SimpleGraph.reachable_sum_inl_iff` — reflection and preservation of reachability inside the left summand of a disjoint graph union, dual to the retained right-summand result and independent of diagrammatic connectivity.
- `IncidenceAlgebra.map_mu_apply` — naturality of the Möbius function under a ring homomorphism, independent of any specific coefficient ring or combinatorial lattice.
- `IncidenceAlgebra.mu_subtype_le_apply` — restriction of the Möbius function to a principal lower interval, a generic interval-closure property used in partition refinements.
- `IncidenceAlgebra.mu_subtype_ge_apply` — restriction of the Möbius function to a principal upper interval, complementary to the lower-interval result and used by partition coarsenings.
- `IncidenceAlgebra.mu_pi_apply` — finite dependent-product factorization of the Möbius function, providing the reusable product decomposition behind partition-lattice Möbius factorization.
- `Finpartition.mu_bot_top_eq_factorial_ite` — total signed-factorial Möbius formula including the exceptional empty finite set, avoiding an implicit nonemptiness side condition.
- `Finpartition.mu_to_top_eq_factorial` — explicit signed-factorial formula from an arbitrary finite partition to top, indexed by its block count.
- `Finpartition.mu_eq_prod_factorial` — closed integer-valued Möbius formula for any interval of the finite-partition lattice, as a product over coarser blocks.
- `Finpartition.cumulantFromMoment_empty` — canonical zero empty-set evaluation of the Möbius-defined cumulant transform; it agrees with formal logarithms and weighted cumulants.
- `Finpartition.sum_Iic_mu_partitionProduct_eq` — incidence-algebra convolution identity over a refinement interval, factoring its Möbius-weighted sum into blockwise cumulants.
- `Combinatorics.PairingOn.interComponentCrossingCount_mod_two_eq_orderedPositionInversions` — parity identification of inter-component crossings with ordered position inversions for arbitrary finite position fibers and injective block order.
- `Combinatorics.PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter` — additive crossing decomposition over local normalized-pair fibers into local crossing counts and an inter-component residual, under strict local position monotonicity.
- `Combinatorics.PairingOn.prod_pairs_eq_prod_components` — generic product factorization over normalized pairing components, assuming kernel compatibility; independent of scalar evaluation weights.
- `Combinatorics.sum_order_eq_mul_prod_sum_familyOrders` — finite-order sum factorization into a scalar and fiber-local order sums under shuffle-weight factorization, including empty fibers.
- `Combinatorics.PairingOn.crossingCount_mod_two_eq_local_add_positionInversions` — crossing parity for two local families presenting the ambient normalized pairs, combining local counts and position inversions without requiring a specific pairing assembly.
- `Combinatorics.SlotShuffle.eq_of_leftSlots_eq` — uniqueness of an order-preserving slot shuffle from the set of its left positions; a substantial reconstruction principle reused by the family-shuffle decomposition.
- `Combinatorics.FamilySlotShuffleTo.blockInversionCount_add_swap` — pairwise inversion-complement identity: the two block orientations together count every cross-block slot pair exactly once.
- `Finpartition.bind_le` — independently refining every block always yields a refinement of the starting partition; this defines the inverse of the refinement-fiber equivalence.

- `Combinatorics.MultiplicativeWeight.cumulantFromMoment_objectMoment_eq_connectedContribution` — generic connected-object Möbius-inversion identity under commutative-ring coefficients. The power-series cumulant bridge specializes this endpoint; inlining it into that analytic consumer would lose the statistics-independent combinatorial statement.
- `SecondQuantization.Common.occupationEnergy_add_const` — energy-shift identity relating a uniform one-particle offset to total occupation number; the existing subtraction theorem supplies its proof but not its directly usable physical statement.
- `SecondQuantization.Common.finiteContinuousOperator_dysonCoeff_eq_coeff` — finite-configuration bridge between algebraic Fock Dyson coefficients and the generic continuous-operator Dyson coefficients; retain the comparison rather than conflating the two constructions.
- `SecondQuantization.Fermionic.AlgebraicFock.create_apply` — canonical `@[simp]` evaluation of the smeared creation operator as left multiplication by the one-particle exterior-algebra element.
- `SecondQuantization.Fermionic.AlgebraicFock.create_comp_self` — canonical `@[simp]` fermionic nilpotency law for a repeated smeared creation operator; it is a physical CAR consequence and not a disposable proof helper.
- `SecondQuantization.Fermionic.AlgebraicFock.finiteHilbertOperator_apply` — evaluation rule transporting an algebraic Fock endomorphism through the finite-Hilbert realization; it expresses the representation's action on vectors.
- `SecondQuantization.Fermionic.AlgebraicFock.star_finiteHilbertOperator_create` — orthonormal-basis adjointness of the finite-Hilbert realizations of creation and annihilation, a substantive operator-theoretic endpoint used by the isometry construction.
- `SecondQuantization.Common.externalInsertionLegCongr_externalLeg` — Interaction-slot relabeling fixes each external leg.
- `SecondQuantization.Common.externalInsertionLegCongr_interactionLeg` — Interaction-slot relabeling preserves the local leg number.
- `SecondQuantization.Common.supportSlotVertexEquiv_inl` — Canonical evaluation of the general slot-splitting vertex equivalence on the external-bearing side.

- `SecondQuantization.Common.externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal` — Reassembled mixed pairing equals the split pairing of the external sector and the ordered vacuum sector for arbitrary external arity; this retains the pairing transport identity without a chamber restriction.
- `SecondQuantization.Common.externalInsertionSlotLegSplitting_right_orderedMixedPosition` — Identifies the ambient mixed position of each ordered vacuum leg for arbitrary external arity.
- `SecondQuantization.Common.ExternalInsertionDiagram.componentMixedPairEquiv_apply` — Canonical evaluation of the general component-local normalized-pair equivalence into the ambient mixed pairing.

- `SecondQuantization.Common.ExternalInsertionDiagram.externalBearing_vacuum_reconstruction` — Canonical reconstruction of an external-insertion diagram from all externally supported components and the vacuum complement; also used in the external-support connectivity argument without imposing connectivity among external insertions.
- `SecondQuantization.Common.ExternalInsertionDiagram.ofSlotSplit_vertexWeight` — Statistics-independent, commutative-monoid factorization of interaction-vertex weights across an external-insertion slot split; the Dyson-sign identity builds on this more general result.
- `SecondQuantization.Common.ExternalInsertionDiagram.ofSlotSplit_externalLabel` — Reassembly preserves the external labels for arbitrary external arity.
- `SecondQuantization.Common.ExternalInsertionDiagram.externalBearingDiagram_externalLabel` — Canonical external-bearing restriction preserves every external label.
- `SecondQuantization.Common.ExternalInsertionDiagram.ofSlotSplit_pairing` — Canonical `@[simp]` computation rule exposing the binary pairing assembled by the external-insertion slot split, rather than a disposable proof-only forwarding lemma.

- `AddAction.exists_finite_orbit_representatives` — Finite orbit quotient implies a finite orbit-covering set without assuming a free action; the existence statement is strictly more general than the unique normal-form result.
- `AddAction.exists_finite_orbit_normal_form` — Free additive actions with finite orbit quotient admit unique group-element/representative decompositions; this is the general mathematical endpoint for lattice/motif normal forms.
- `CartesianProjectors.outer_add_transverse` — Canonical longitudinal/transverse numerator decomposition, valid over a commutative ring including at the zero vector; used in the orbital-relaxation spectral decomposition.
- `CartesianProjectors.outer_mul_transverse` — Canonical annihilation of the transverse numerator by the longitudinal rank-one matrix; independent of division or a nonzero norm.
- `CartesianProjectors.transverse_mul_outer` — The reverse annihilation identity is the other order of the longitudinal/transverse orthogonality law.
- `CartesianProjectors.transverse_mul_self` — Canonical squared-norm-scaled idempotence of the transverse numerator, without a nonzero-norm hypothesis.
- `Combinatorics.SumEquiv.card_rightImage` — Canonical `@[simp]` cardinality rule for the right image of a sum equivalence; users need not exchange the two summands to normalize this expression.
- `Combinatorics.SumEquiv.mem_rightImage_iff` — Canonical `@[simp]` membership characterization of the right image, paired with the left-image rule.
- `BesselSecondKind.realWronskianCondition_concreteSeries` — Instantiates the real-argument Wronskian condition with the concrete second-kind series; this bundles the analytic normalization used by the crossed-X benchmark endpoints.
- `QuantumTheory.DensityOperator.expectation_nonneg_of_isPositive` — Canonical positivity law of the density-state expectation on positive bounded observables; its complex-valued statement uses the ordered complex scalar structure and does not merely assert positivity of a real-part projection.
- `PVM.ofEffects_E` — Canonical `@[simp]` singleton-effect computation rule for a discrete PVM constructed from effects, even though its proof uses the underlying POVM rule.
- `QuantumTheory.bornPMF_apply` — Canonical `@[simp]` bridge from evaluation of the discrete Born PMF to the measurable-event probability at a singleton.

- `HilbertBasis.hasSum_weighted_norm_sq_inner` — Weighted Parseval identity for an arbitrary vector family, preserving the total squared-norm sum; shared by weighted coefficient summability and Hilbert–Schmidt estimates.
- `InternalSpace.inPlaneSpinRotation_conjugate_diagonal` — Diagonal matrix entries are invariant under the concrete spinor conjugation, independently of the off-diagonal phase factors.
- `FiniteAngularKernel.signedAxis_total_moment` — Dimension-independent total angular gain moment for a signed-axis kernel; the octahedral model is only its three-dimensional specialization.
- `Finset.orderEmbOfFin_comp_image` — Coherence of increasing finite-set enumerations under restriction to a subset of indices, independently of its diagrammatic consumer.
- `SecondQuantization.Fermionic.completedFreeModeTruncatedGibbsDensityOperator_apply_basis` — Spectral action of the finite-mode truncated Gibbs density operator in the occupation basis, with the normalized truncated probability as eigenvalue.
- `Finpartition.weightedPartitionSum_mul_elementWeights` — Covariance of the weighted partition sum under multiplicative element weights, with arbitrary partition weights and no nonvanishing assumption.
- `Finsupp.tsumTrace_diagonalOperator_comp_eq_zero_of_carriesShift` — Grading selection rule: a nonzero homogeneous shift has zero diagonal trace after any diagonal weighting.
- `SecondQuantization.Bosonic.hasSum_particleNumber_boltzmannWeight` — Exact particle-number-weighted Boltzmann series and its product value under positive thermal energies; a free-boson thermal observable boundary.
- `SecondQuantization.Common.BlochDeDominicis.indexedPeel_sum_eq_firstPair` — Statistics-independent reindexing of the exchange recurrence to the first-pair sum under the explicit scalar exchange-to-pair hypothesis.
- `SecondQuantization.Common.interactionSector_component_unique` — Uniqueness of the connected component containing an interaction vertex, expressed in terms of the projected interaction sector.

- `Combinatorics.Pairing.sign_eq_of_partner_blockPair` — Permutation sign for any presentation of a normalized pairing, including arbitrary endpoint reversals; separates the within-pair orientation contribution from the crossing parity.
- `Combinatorics.PairingOn.symmetrizedComponentCrossingCount_mod_two_eq_zero_of_even_fiber` — Representation-independent crossing-parity theorem for distinct components with uniform relative order on even-sized fibers; the quartic diagram is one specialization.
- `ContinuousLinearMap.IsTraceClass.orthogonal_span_eq_bot_of_sum_diagonalExpectationValue_eq_traceNorm` — Completeness criterion for an orthonormal family saturating the trace norm of a positive trace-class operator with strictly positive unit-vector diagonal values, independent of the Gibbs application.
- `ContinuousLinearMap.vectorSpectralMeasure_univ` — Normalization of the scalar spectral measure of a bounded self-adjoint operator at an arbitrary vector; no eigenbasis or unit-vector assumption is needed.
- `PolarRadialKernels.integral_polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second` — Integrated first-harmonic recurrence for arbitrary radial weights, retaining the zero-argument case and finite cutoff without dividing by the Fourier argument.
- `QuantumTheory.Models.MassiveDirac.tendsto_targetCenteredInterbandBastinPairIntegral_re_berryCurvature` — Model-level identification of the isolated, unweighted ordered interband pole integral limit with the Berry-curvature coefficient under the explicit nondegeneracy and window hypotheses; not a full conductivity limit.
- `QuantumTheory.im_inner_self_resolvent_apply` — Imaginary-part identity for the resolvent quadratic form of a bounded self-adjoint operator at any nonreal spectral parameter; the signed regulator and finite disorder ensemble are downstream applications.
- `SecondQuantization.Common.externalInsertionSlotLegSplitting_left_strictMono` — Order preservation of the canonical external-support inclusion into the flattened fixed-order slot array; needed independently of any chosen pairing or sign.
- `SecondQuantization.Common.externalInsertionSlotLegSplitting_orderedRight_strictMono` — Order preservation of the canonically enumerated vacuum-sector inclusion into the flattened ambient slot array; complements the external-support inclusion.

- `Algebra.mul_sum_inv_smul_eq_one_of_diagonal_action` — Constructs a right inverse from a complete diagonal action in a semiring without requiring subtraction or spectral theory.
- `Algebra.resolvent_eq_sum_inv_smul_of_diagonal_action` — Provides a finite algebraic resolvent expansion for transport without orthogonality or topology.
- `Algebra.sum_smul_mul_of_orthogonalIdempotents` — Extracts a coefficient by right multiplication with an idempotent, independently of PVM structure.
- `Algebra.sum_smul_sq_of_orthogonalIdempotents` — Reduces the square of a weighted orthogonal family to coefficient squares for band trace calculations.
- `BesselRadialMoments.besselJ_zero_sq_add_one_sq_tendsto_zero` — Decay of the radial Bessel energy, independent of any integrated moment.
- `BesselRadialMoments.tendsto_integral_besselJ_one_sq_div` — The order-one radial moment limit 1/2 without a Wronskian-pair hypothesis.
- `BesselRadialMoments.tendsto_integral_wronskianBesselIntegrand_one_div_pi` — The universal limit 1/π for a normalized Wronskian pair, independent of any Massive Dirac application.
- `Combinatorics.Pairing.crossingCount_eraseZeroPair` — Exact crossing-number decomposition under first-pair deletion, retaining information beyond parity.
- `Combinatorics.Pairing.crossingsWithFirstPair_mod_two` — Boundary crossing parity for the first pair, independent of the pairing weights.
- `Combinatorics.Pairing.pow_crossingCount_eraseZeroPair` — Multiplicative first-pair deletion formula over arbitrary monoids, not just commutative scalar weights.
- `Combinatorics.moment_eq_pairing_sum_of_first_pair_recursion` — The abstract passage from admissible first-pair recursion to a moment pairing sum, independent of thermal specialization.
- `Finpartition.reindexUniv_orderedBlockInversionCount` — Invariance of ordered-block inversions under monotone reindexing to a subset, needed for external-subset signs.
- `Finpartition.shuffleOfIncreasingOrderFull_blockSlotSet` — Identifies a block's occupied positions on the full finite index, used to compare external-insertion signs.
- `Finpartition.shuffleOfIncreasingOrderFull_orderedBlockInversionCount` — Preserves the ordered block inversion count across the full-size cast used in external-insertion signs.
- `Finpartition.weightedCumulantFromMoment_eq_sub_properPartitions` — Exposes the nonempty support recursion without unfolding the well-founded fixpoint or dependent block products.
- `Finpartition.weightedCumulantFromMoment_mul_elementWeights` — Transfers elementwise rescaling through the inverse moment transform without requiring invertible weights.
- `Finpartition.weightedPartitionSum_eq_of_proper_zero` — Recovers the top block from vanishing proper subset values independently of all proper partition weights.
- `Finsupp.hasAlgebraicDerivAt_of_matrixEntries` — Reconstructs the algebraic derivative from finite matrix entries without choosing an operator norm.
- `HasAlgebraicDerivAt.const_smul` — Exposes constant scalar multiplication as a derivative rule without requiring callers to construct a scaled identity map.
- `HasAlgebraicDerivAt.sum` — Transports scalarwise differentiation through arbitrary finite sums in modules without a topology.
- `L2Multiplication.inner_multiplicationOperator_eq_integral` — Converts an abstract L² expectation to a representative-independent integral for arbitrary measures, used by the 1D specialization.
- `L2Multiplication.multiplicationOperator_norm_le` — Bounds the operator norm by the essential supremum on arbitrary measure spaces without assuming equality or finite measure.
- `L2Multiplication.realMultiplicationOperator_symmetric` — Establishes the L² inner-product symmetry of real bounded multipliers before specialization to the real line.
- `LeanCondensedMatter.Crystal.blochPhase_add_inv_eq_two_cos` — Converts a Bloch character and its inverse to the real cosine discriminant used by Kronig–Penney.
- `LeanCondensedMatter.Crystal.blochPhase_apply` — Exposes the positive-sign exponential convention without unfolding the additive character structure.
- `LeanCondensedMatter.Crystal.mem_reciprocalLattice_iff_blochPhase_eq_one` — Characterizes reciprocal-lattice membership by trivial phase on every direct-lattice translation.
- `List.Pairwise.idxOf_lt_iff_of_ne` — Converts index order to an antisymmetric relation for distinct members of a pairwise list without requiring a linear order or a duplicate-free list.
- `List.idxOf_flatMap_block_lt_iff` — Within one block, flattened index order agrees with local order without decidable equality on the event type; the distinct-block comparison does not cover this case.
- `Lorentzian.strictThresholdPoleWeight_at_cutoff` — Canonical symmetric-window half weight π / 2 at the strict cutoff.
- `Lorentzian.strictThresholdPoleWeight_of_above` — Canonical simplification to zero weight strictly above the cutoff.
- `Lorentzian.strictThresholdPoleWeight_of_below` — Canonical simplification to full weight π strictly below the cutoff.
- `Lorentzian.tendsto_strictThreshold_spectralKernel_finite_window` — One-sided zero-width limit of the finite-window Lorentzian integral for every positive window radius and all three cutoff regimes.
- `OscillatoryIntegral.spectralProfile_decay` — Decay of the spectral profile at infinity independently of a unit-mass condition.
- `OscillatoryIntegral.tendsto_scaled_spectralProfile_of_mass` — Approximate-identity limit for the scaled spectral kernel with explicit unit mass.
- `OscillatoryIntegral.timeIntegral_of_ne_zero` — Nonresonant complex time-integral formula retaining the phase, not only its norm.
- `OscillatoryIntegral.timeIntegral_zero` — The resonant case excluded by the nonzero-frequency formula, used by the static-transition theory.
- `QuantumTheory.LinearResponse.ResponseChannel.hasDerivAt_sourceCoupledExpectation_zero_of_bound_retarded` — The derivative of the source-dependent measured expectation including its contact variation.
- `QuantumTheory.LinearResponse.ResponseChannel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_bounded_stationary_pos` — Infinite observation-time limit in a bounded free system, deriving measurability instead of assuming it.
- `QuantumTheory.LinearResponse.ResponseChannel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary_pos` — Measurability-based limit for a general unitary group without a bounded generator hypothesis.
- `QuantumTheory.LinearResponse.ResponseChannel.infiniteTimeAdiabaticResponse_eq_of_displacement_boundary` — Abstract conversion from a finite-time displacement boundary identity to the infinite-time response.
- `QuantumTheory.LinearResponse.commutatorSusceptibility_eq_timeDifference_of_stationary` — Reduces the ungated two-time commutator to relative time without imposing causal support.
- `QuantumTheory.LinearResponse.retardedSusceptibility_eq_zero_of_lt` — Provides the causal-support simp rule for strictly pre-source times, leaving equal time intact.
- `QuantumTheory.LinearResponse.retardedSusceptibility_sameTime_eq_commutatorVariation` — Identifies the equal-time response with the signed source commutator used in finite-time response.
- `QuantumTheory.LinearResponse.sourceCoupledInteractionPropagator_eq_positiveSourceDyson` — Exact all-order transfer between the Hamiltonian source sign and the positive-source Dyson convention.
- `QuantumTheory.LinearResponse.sourceCoupled_responseIntegral_eq_retardedSusceptibility` — Standalone integral sign conversion at nonnegative time, without the channel-derivative hypotheses.
- `QuantumTheory.LinearResponse.tendsto_adiabaticFrequencyPhase_mul_of_bounded` — Vanishing boundary term for an arbitrary bounded complex function times a positively damped phase.
- `QuantumTheory.Models.MassiveDirac.bastinXYBandBlockTrace_opposite_source_radial` — Explicit purely imaginary radial interband current trace.
- `QuantumTheory.Models.MassiveDirac.continuous_finiteCutoffContinuumBornDysonRadialGreenEntryKernel` — Entrywise momentum continuity on the real line at finite regulator, stronger than integrability on a fixed cutoff interval.
- `QuantumTheory.Models.MassiveDirac.continuumBornUpperBandCollision_firstHarmonic` — The finite-circle collision eigenvalue on arbitrary first angular harmonics is minus the transport rate.
- `QuantumTheory.Models.MassiveDirac.continuumBornUpperBandSingleParticleScatteringRate_eq_prefactor_mul_angularWeight` — Normalization bridge between the single-particle rate and its Fermi-circle angular weight.
- `QuantumTheory.Models.MassiveDirac.continuumBornUpperBandTransportLifetime_eq_factor_mul_singleParticleLifetime` — Explicit lifetime ratio independently of a ladder approximation, used to identify the weak-disorder vertex coefficient.
- `QuantumTheory.Models.MassiveDirac.continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate` — Rate comparison without division by a scattering rate, valid at zero disorder strength.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffBornDysonRadialScalarMidpointGrid_zero_count` — Canonical simplification of the empty midpoint grid at arbitrary cutoff.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffBornDysonRadialScalarMidpointGrid_zero_cutoff` — Canonical simplification for zero interval width at arbitrary grid resolution.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffBornRadialMidpoint_mem_Ioo` — Strict interior sampling at a valid midpoint and positive cutoff, excluding both endpoints.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_y_zero_mass` — Pointwise massless vanishing in the y channel before integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_z_zero_mass` — Pointwise massless vanishing in the z channel before integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_yz_zero_mass` — Integrated y/z vanishing at zero mass and finite positive width under the physical cutoff and disorder assumptions.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_z_minor_eq_k0_sub_k2` — Isolates a common first-harmonic factor of a radial-current minor in the crossed trace.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_generator_amplitude` — Identifies the pointwise antisymmetric X trace with twice the generator amplitude before Hall integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_radialAxis_eq` — Equates the two-dimensional X/Psi trace with the signed-radius axis representation.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude_eq_retarded` — Reduces the regulated X amplitude to the retarded generator alone under nonzero broadening, without the stronger hypotheses for the trace reduction.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude_zero_mass` — Massless finite-radius X amplitude vanishing, used by the Hall response.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedXGreenMinors_eq_generators` — Expresses all three independent X Green minors in scalar generators and radial derivatives before contraction with the current block.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary_eq_rungSolvedProvenance` — Algebraic identification of the surface boundary momentum integral with the two rung-solved contributions, independent of a weak-disorder limit.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue` — UV limit of the frozen-self-energy kernel, including nonzero disorder.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialFrozenUVValue_eq_besselJCenter` — Bessel-J representation including the normalization of the physical momentum measure.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliScalarCoefficient` — Pointwise scalar projection onto the zeroth angular harmonic before any regularity hypotheses for integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliVectorCoefficient` — Pointwise decomposition into the first cosine x channel, vanishing y channel, and zeroth z channel before integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialGreenScalarZ_zero_disorder_tendsto_atTop` — Joint convergence of the physical scalar and Pauli-z channels from the common generating function.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialGreen_ra_scalar_x_minor_eq_k0_sub_k2` — Fixes the sign and factor of the advanced–retarded scalar/x minor at negative radius.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialGreen_ra_xz_minor_eq_harmonic_moments` — Resolves the positive-radius advanced–retarded x/z minor into its radial harmonic moments.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_neg_radius` — Full-matrix σ_z conjugation under signed-radius reversal, independent of a crossed trace contraction.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_zero_disorder_tendsto_atTop` — Zero-disorder diagonal limit when both cutoffs increase together.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonShiftMatrix_mul_greenMatrix` — Matrix-level right inverse assuming only that the denominator is nonzero.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonShiftOperator_mul_greenOperator` — Bounded-operator right inverse for the physical shift including self-energy.
- `QuantumTheory.Models.MassiveDirac.norm_radialInterbandCurrentAmplitude_le` — Momentum-uniform interband amplitude bound including zero energy.
- `QuantumTheory.Models.MassiveDirac.norm_radialSpectatorResolvent_le_inv_margin` — Uniform spectral-margin bound for the spectator resolvent on either spectral side.
- `QuantumTheory.Models.MassiveDirac.star_finiteCutoffContinuumBornDysonGreenOperator` — Finite-width adjoint relation between the retarded and advanced Green operators.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonOrderedXYRungSolvedProvenance_disorder_zero` — Joint one-sided limit of the two rung-solved components, consumed by the noncrossing conductivity classification.
- `QuantumTheory.Observable.eigenbasisPVM_bornMeasure_map` — Identifies the full Born distribution after merging degenerate eigenvalue labels, not just its mean.
- `QuantumTheory.Observable.integral_spectralMeasure` — Identifies the scalar spectral integral of a continuous test function with the density-state expectation of its continuous functional calculus.
- `QuantumTheory.Observable.measurementExpectation_eq_discrete` — Connects the general spectral mean to the finite eigenbasis measurement via integration against the pushed-forward distribution.
- `QuantumTheory.Observable.measurementExpectation_spectralOperatorIntegral` — Represents Born means of bounded measurable functions by spectral operator integrals without assuming continuity.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.isUnit_one_sub_freeGreenLadder_of_smallPotential` — Passes from a microscopic small-potential bound to invertibility of the free-Green ladder.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.norm_retardedAdvancedLadderCLM_le_uniformPotential_sq` — Operator-norm bound for finite ladder maps with arbitrary retarded and advanced inputs.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.norm_secondMoment_le_uniformPotential_sq` — Uniform bound for the uncentered second-moment action on an arbitrary kernel.
- `QuantumTheory.Transport.inPlaneLadderCLM_apply` — Normalizes the bounded ladder operator to its vector action for coordinate simplification.
- `QuantumTheory.Transport.inPlaneLadderSolvedVector_eq_resummedLadderVertex` — Identifies the explicit vector solution with the generic resummed vertex used by the Massive Dirac dressed current.
- `QuantumTheory.Transport.inPlaneLadderSolvedVector_zero_transverse` — Reduces the unmixed rung to a scalar longitudinal factor and zero transverse response at the weak-disorder boundary.
- `QuantumTheory.Transport.inPlaneShiftMatrix_det` — Normalizes the shifted matrix determinant to the scalar ladder denominator for the invertibility criterion.
- `QuantumTheory.Transport.regularizedTracedBastinEnergyIntegral_eq_spectral` — Identifies the occupation-weighted traced Bastin energy integral with its finite eigenbasis integral at positive broadening, without taking a DC limit.
- `QuantumTheory.Transport.tendsto_finiteLadderVertex_of_norm_lt_one` — Convergence of finite ladder sums under an explicit inverse and contraction bound without imposing completeness.
- `QuantumTheory.bandEnergyMeasure_Iio` — The strict cumulative count identifies the pushforward below μ with the occupied-region measure, excluding Fermi-level atoms.
- `QuantumTheory.bandEnergyMeasure_restrict_Iio_of_strictMonoOn` — On a strictly increasing branch, this identifies the restricted energy count with the momentum interval below the Fermi point.
- `QuantumTheory.bandEnergyMeasure_singleton` — The mass at a single energy counts its Fermi-surface states even when no density of states exists.
- `QuantumTheory.bornMeasure_eq_of_effect_eq` — Transfers equality of measurable effects to equality of state distributions without identifying POVMs on nonmeasurable sets.
- `QuantumTheory.bornMeasure_pure` — Identifies the spectral mixture for a pure state with the normalized vector's diagonal measure.
- `QuantumTheory.bornProbability_le_one` — Bounds the NNReal trace probability directly without requiring callers to coerce into extended reals.
- `QuantumTheory.damping_eq_hbar_div_two_lifetime` — Recovers the pole half-width from the single-particle lifetime under the total reciprocal convention, without a nonzero damping hypothesis.
- `QuantumTheory.eigenbasisGibbsProbability_add_const` — Common energy shifts leave the normalized Gibbs law invariant before any density operator is chosen.
- `QuantumTheory.gibbsState_minimizes_helmholtzFreeEnergy` — The positive-temperature variational principle directly compares the Gibbs state with any density operator.
- `QuantumTheory.hasSum_negMulLog_eigenbasisGibbsProbability` — The scalar Gibbs entropy identity separates finite mean energy from partition summability without assuming a Hilbert basis.
- `QuantumTheory.helmholtzFreeEnergy_eq_iff_eq_gibbsState` — The equality criterion identifies the unique saturating state for every nonzero inverse temperature, independently of the positive-temperature bound.
- `QuantumTheory.integral_bandEnergyMeasure` — The test-function identity transfers energy averages to momentum space without assuming an absolutely continuous spectrum.
- `QuantumTheory.measurementExpectation_map` — Transports a real measurement mean across outcome relabeling by composing the readout with the measurable map.
- `QuantumTheory.norm_exp_dampedPole_sq` — Squaring a damped pole amplitude gives the probability decay rate with the factor of two, independently of the real energy.
- `QuantumTheory.resolvent_apply_eigenvector` — The scalar action of a resolvent on an eigenvector requires neither self-adjointness nor a transport regulator.
- `QuantumTheory.signed_im_inner_intervalIntegral_nonpos` — Passes the dissipativity sign through operator-valued interval integration independently of the model and regulator.
- `QuantumTheory.vonNeumannEntropy_gibbsState` — The entropy identity includes finiteness and covers zero inverse temperature, where division by inverse temperature is unavailable.
- `SecondQuantization.Bosonic.FreeThermalField.norm_matrixCoeff_orderedProduct_le` — The polynomial growth estimate bounds arbitrary ordered diagonal coefficients independently of temperature, chemical potential or Gibbs summability.
- `SecondQuantization.Bosonic.comm_create_annihilate` — The reverse mixed CCR supplies the negative Kronecker delta directly for creation-first exchanges in the thermal operator peel.
- `SecondQuantization.Bosonic.eigenbasisGibbsSummable_freeEigenvalue` — Positive energies and positive inverse temperature suffice for a finite mode set even though the occupation space is infinite.
- `SecondQuantization.Bosonic.eigenbasisGibbsSummable_grandCanonicalEnergy` — The finite-mode grand-canonical criterion needs only positive inverse temperature and a chemical potential below every mode energy.
- `SecondQuantization.Bosonic.eigenbasisGibbsSummable_grandCanonicalEnergy_of_mode` — For arbitrary mode sets this lifts shifted one-particle summability and positive scaled gaps to the full grand-canonical occupation sum.
- `SecondQuantization.Bosonic.grandCanonicalAlgebraicPartition_eq_coe_grandCanonicalPartitionFunction` — Identifies the algebraic diagonal sum with the real grand partition function without assuming convergence; used in the completed heat trace proof.
- `SecondQuantization.Bosonic.tsumTrace_annihilate_comp` — Moves annihilation across the algebraic Fock diagonal trace by occupation reindexing, independently of Gibbs weights.
- `SecondQuantization.Bosonic.tsumTrace_create_comp` — Moves creation across the algebraic Fock diagonal trace without a Gibbs assumption, as used by the creation case of KMS rotation.
- `SecondQuantization.Common.BlochDeDominicis.PairingOn.weight_boson` — Normalizes every bosonic pairing weight to one without counting crossings.
- `SecondQuantization.Common.BlochDeDominicis.PairingOn.weight_fermion` — Exposes the fermionic crossing sign for the grand-canonical Gibbs pairing sum.
- `SecondQuantization.Common.BlochDeDominicis.four_position_pairings_and_weights` — Checks exhaustiveness and the adjacent, crossing and nested weights (1, ζ, 1) in the four-point formula.
- `SecondQuantization.Common.BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq` — Reduces statistics phases modulo two in Gibbs recursion, in particular from 2m + 1 to 1.
- `SecondQuantization.Common.ExternalInsertion.blockLegEmbedding_strictMono` — Strict monotonicity of the full flattened Wick-leg embedding fixes the canonical order of both sources and quartic legs, not just the sources.
- `SecondQuantization.Common.ExternalInsertion.componentPartition_assembleDiagram` — Identifies the actual graph component partition of assembled connected diagrams with the assigned vertex partition, enabling recovery of blocks from connectivity.
- `SecondQuantization.Common.ExternalInsertion.legEquiv_symm_externalLeg` — The inverse leg equivalence embeds a local external leg at its canonical ambient source index, independently of quartic-vertex coordinates.
- `SecondQuantization.Common.ExternalInsertion.legEquiv_symm_interactionLeg` — The inverse leg equivalence transports the interaction vertex while preserving its Fin 4 slot, distinguishing vertex relabeling from leg permutation.
- `SecondQuantization.Common.grandCanonicalEnergy_vacuum` — The vacuum simp rule normalizes the grand-canonical generator without unfolding particle number.
- `SecondQuantization.Common.grandCanonicalGibbsDensityOperator_shift_invariant` — The normalized full-Fock state is independent of a common energy and chemical-potential shift under explicit summability.
- `SecondQuantization.Common.grandCanonicalGibbsSummable_shift_iff` — The equivalence transports the existence hypothesis required to construct the shifted Gibbs state.
- `SecondQuantization.Common.grandCanonicalPartitionFunction_shift_invariant` — The grand partition function is independent of the common energy origin without a summability premise.
- `SecondQuantization.Common.hasSum_dysonTwoInsertionTraceCoeff` — Identifies the ordered three-interval Dyson convolution with the unnormalized thermal trace for two noncommuting insertions.
- `SecondQuantization.Common.interactionSectorComponentEquiv_fst` — Identifies the first projection of the sector decomposition with the actual graph component of the ambient interaction vertex.
- `SecondQuantization.Common.interactionSector_eq_filter` — Converts right-summand membership into the ambient filter used by external insertion block connectivity.
- `SecondQuantization.Common.prod_eq_prod_interactionSectors` — Factors vertex weights by connected component while preserving their ambient subtype for mixed-order diagrams.
- `SecondQuantization.Common.sum_interactionSector_card_eq` — Accounts for all ambient interaction vertices when assembling the fermionic component integral.
- `SecondQuantization.Fermionic.Transport.tendsto_twoModeFockHallKuboResponse_re` — The one-sided clean limit for a normalized diagonal Fock state supplies the gapped two-mode input to the massive Dirac pointwise Hall result.
- `SecondQuantization.Fermionic.Transport.twoModeFockHallKuboResponse_re` — The exact finite-broadening Hall coefficient holds even at a closed gap, unlike the clean limit.
- `SecondQuantization.Fermionic.completedAnnihilate_mem_completedFreeHamiltonianDomain` — Annihilation preserves the maximal weighted domain, so the unbounded free Hamiltonian can act after lowering occupation.
- `SecondQuantization.Fermionic.completedAnticomm_createField_createField` — Establishes the creation-creation CAR for arbitrary square-summable coefficients, used to prove nilpotence in the exterior lift.
- `SecondQuantization.Fermionic.completedCreateField_basisState` — Normalizes a smeared creation field on a basis vector to the original mode operator, as needed for exterior-lift density.
- `SecondQuantization.Fermionic.completedCreate_mem_completedFreeHamiltonianDomain` — Creation preserves the maximal weighted domain, so the unbounded free Hamiltonian can act after raising occupation.
- `SecondQuantization.Fermionic.completedFreeHamiltonian_annihilate_commutator` — The annihilation commutator on the invariant domain realizes the negative mode-energy shift as an equality of linear maps.
- `SecondQuantization.Fermionic.completedFreeHamiltonian_create_commutator` — The creation commutator on the invariant domain realizes the positive mode-energy shift as an equality of linear maps.
- `SecondQuantization.Fermionic.completedModeTruncation_apply` — Normalizes finite-mode truncation coefficients by testing whether every occupied mode lies in the cutoff.
- `SecondQuantization.Fermionic.completedNumberOperator_apply` — Reduces a number-operator coefficient on an arbitrary completed Fock vector to the occupation membership test.
- `SecondQuantization.Fermionic.completedNumberOperator_basisState` — Gives the zero-or-one action on occupation basis vectors without expanding coordinates.
- `SecondQuantization.Fermionic.constantCoeff_connectedBilinearObservableDysonSeries_eq_gibbs` — Identifies the connected series at zero perturbative order with the free grand-canonical Gibbs cumulant, including the stable equal-time ordering and disconnected subtraction.
- `SecondQuantization.Fermionic.create_comp_annihilate_eq_numberOperator` — Identifies the signed ladder product with the order-independent occupation projector before Hilbert completion.
- `SecondQuantization.Fermionic.create_comp_self` — Exposes Pauli exclusion as creation nilpotence in the occupation representation without requiring a CAR expansion.
- `SecondQuantization.Fermionic.inner_completedCreateField_vacuum` — Identifies the vacuum-created one-particle sector isometrically by recovering the full complex inner product.
- `SecondQuantization.Fermionic.lie_totalNumberOperator_annihilate` — Exposes the negative unit charge of annihilation as a total-number commutator for operator calculations.
- `SecondQuantization.Fermionic.lie_totalNumberOperator_create` — Exposes the positive unit charge of creation as a total-number commutator for operator calculations.
- `SecondQuantization.Fermionic.norm_completedCreateField_le` — Bounds the operator norm of a completed creation field by the one-particle norm independently of support size.
- `SecondQuantization.Fermionic.tendsto_completedModeTruncation` — Establishes strong convergence along the directed net of finite mode sets without requiring a countable exhaustion.

- `Combinatorics.FamilySlotShuffleTo.ambientRelabel_owner` — Identifies the owner of an ambient slot after passing between two family shuffles.
- `Combinatorics.FamilySlotShuffleTo.ambientRelabel_strictMono_ownerFiber` — Proves that the relative permutation does not reorder slots inside a fixed owner fiber.
- `Combinatorics.FamilySlotShuffleTo.castTotalEquiv_ambientRelabel` — Describes the relative permutation under a change of ambient cardinality by conjugation.
- `Combinatorics.FamilySlotShuffleTo.castTotalEquiv_owner` — Computes the owner of a slot after the ambient finite ordinal is recast.
- `Combinatorics.FamilySlotShuffleTo.legEquiv_strictMono` — Lifts blockwise slot and fiber order to lexicographic order on dependent legs.
- `Combinatorics.FamilySlotShuffleTo.reindexEquiv_ambientRelabel` — Shows that renaming blocks leaves the relative ambient permutation unchanged.
- `Combinatorics.FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne` — Compares distinct blocks independently of the local coordinates when counting sign inversions.
- `Combinatorics.FiniteIndex.evenBlockLexEquiv_strictMono` — Transports flattened even-width row order to the lexicographic sigma order used by external insertions.
- `Combinatorics.FiniteIndex.local_add_block_mul_lt_iff` — Characterizes row-major order using raw coordinates, including the within-block case needed in external diagram comparison.
- `Combinatorics.FiniteIndex.ofFn_blockEquiv` — Identifies fixed-width row-major enumeration with concatenation without assuming a commutative reduction.
- `Combinatorics.FiniteIndex.prod_ofFn_dependentBlockOrderIso` — Regroups an ordered product across variable-width blocks for arbitrary monoids, preserving noncommutative order.
- `Combinatorics.Pairing.cast_eq_transport` — Reconciles equality transport of a pair count with relabeling its flattened finite positions in external diagram assembly.
- `Combinatorics.Pairing.eraseZeroOrderIso_partner` — Transports the residual partner through the increasing embedding to the original partner, the canonical simplification for comparing normalized pairs after erasure.
- `Combinatorics.Pairing.insertFirstPair_partner_zero` — Computes the partner of zero after inserting the first pair without exposing the underlying sum equivalence or Boolean pairing.
- `Combinatorics.PairingOn.crossingCount_eq_sum_orientedComponentCrossingCount` — Decomposes the exact crossing count into ordered component contributions before any assumption about order preservation or parity.
- `Combinatorics.PairingOn.crossingCount_mod_two_eq_sum_localCrossingCount_of_even_fiber` — Even leg fibers with uniform relative order cancel all intercomponent crossing parity, permitting varying local arities.
- `Combinatorics.PairingOn.eq_facingLeg_of_mem` — Uniqueness of the selected endpoint of a crossing pair, independent of any graph or choice of component.
- `Combinatorics.PairingOn.evaluation_eq_mul_prod_components` — Factors both the global weight and the local pair kernels over components, keeping a residual scalar for crossing signs.
- `Combinatorics.PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul` — Factorizes a split pairing evaluation with the exact shuffle weight without imposing symmetry on the two local kernels.
- `Combinatorics.PairingOn.even_card_left` — Parity of a summand follows from even cardinality of the other summand without requiring either side to be partner-invariant.
- `Combinatorics.PairingOn.facingLeg_mem_and_partner_not_mem` — Characterizes the facing endpoint as inside the selected domain with its partner outside, independently of any graph.
- `Combinatorics.PairingOn.ne_pair_of_mem_of_boundary` — Separates the endpoints of a pair internal to a domain from a crossing cut even without a vertex incidence map.
- `Combinatorics.PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt` — An increasing image of a local pair preserves its endpoint order under normalization, allowing nonsymmetric contraction kernels.
- `Combinatorics.PairingOn.ofSplit_partner_inr` — Canonical simplification of the assembled partner at a right injection, symmetric to the left-injection computation rule.
- `Combinatorics.PairingOn.ofSplit_reindex` — Assembling two pairings is invariant under independent local changes of coordinates, including order-reversing changes.
- `Combinatorics.PairingOn.partner_splitLeft` — Explicit conditional bridge from the ambient partner to left restriction coordinates, not an unconditional simplification rule.
- `Combinatorics.PairingOn.sigmaCongrRight_transport` — Independent fiber relabelings commute with assembling a dependent sum of perfect pairings, without a global ordering assumption.
- `Combinatorics.PairingOn.sigmaCongrRight_transport_partner_fst` — Partners stay within the same component after arbitrary ambient relabeling, which constrains adjacency in the vertex graph.
- `Combinatorics.PairingOn.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount` — Relates the triangular sum over a linearly ordered family of endpoint pairs to crossing parity, independently of endpoint orientation.
- `Combinatorics.SlotShuffle.sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded` — The binary shuffle product formula for measurable locally bounded integrands factors ordered-simplex integrals without requiring continuous time dependence.
- `Combinatorics.VertexDiagram.card_groupedLeg` — The arity of a grouped vertex is the sum over its fiber, allowing unequal arities and empty fibers.
- `Combinatorics.VertexDiagram.componentPartition_reassemble` — Reassembling connected diagrams recovers their prescribed vertex partition, not just the underlying family of pairings.
- `Combinatorics.VertexDiagram.orderedData_crossingCount_mod_two_eq_sum_components` — For even vertex arities, the parity of the ordered crossing count factors through the connected components independently of their shuffle.
- `Combinatorics.VertexDiagram.pow_card_mul_vertexWeight_eq_prod_components` — This multiplicative decomposition splits both the per-vertex scalar power and the label weights over connected components.
- `Combinatorics.VertexDiagram.restrictComponent_adj_iff` — Restriction to a component reflects as well as preserves adjacency, identifying exactly the induced incidence graph.
- `Combinatorics.VertexDiagram.restrictComponent_isConnected` — This establishes connectivity of each restricted diagram, including a component consisting of one isolated zero-leg vertex.
- `Combinatorics.finSumFinEquiv_map_val_le_iff` — Componentwise strictly monotone reindexings preserve and reflect finite-sum rank order even when the offsets change.
- `Combinatorics.pairEndpointInversionCount_mod_two_eq_crossesIndicator` — Identifies geometric crossing with the parity of four comparisons for arbitrary disjoint ordered pairs, without choosing an ambient matching.
- `Combinatorics.standardSlotEquivOfCardEq_comp_of_strictMono` — Slot standardization is natural under increasing equivalences of subsets, not arbitrary relabelings.
- `Combinatorics.standardSlotEquivOfCardEq_symm_coe` — Canonical simp rule computing the ambient index of an inverse standardized slot by increasing enumeration.
- `Combinatorics.transposition_wordLength_eq_card_sub_card_orbitFinpartition` — Identifies reflection length with the ambient cardinality minus the number of permutation orbits, explicitly counting fixed points.
- `ContinuousLinearMap.exists_diagonal_hilbertBasis` — Provides a full Hilbert basis diagonalizing a compact self-adjoint operator with real weights, including the zero eigenspace.
- `ContinuousLinearMap.hilbertBasis_apply_eq_zero_of_not_mem_eigenvector_range` — Any Hilbert basis extending the nonzero eigenvector family has all remaining vectors in the kernel, independently of how the extension was chosen.
- `ContinuousLinearMap.orthogonal_closure_span_eigenvectorFamily` — Identifies the kernel as the orthogonal complement of the closed nonzero spectral span without choosing a basis of the kernel.
- `ContinuousLinearMap.spectralEvent_diagonal` — Identifies diagonal matrix elements of a spectral projection with scalar spectral masses without a pure-point assumption.
- `ContinuousLinearMap.spectralEvent_mul` — Intersection of measurable events becomes multiplication of spectral projections, giving idempotence and commutativity without a discrete spectrum.
- `Finset.restrictEvenOrder_eq_of_eq` — Identifies increasing restrictions after transporting the pair-count index along equality of even subsets.
- `InternalSpace.pauliBasis_linearIndependent` — Provides independence of the three Pauli matrices and hence of restricted axis families.
- `InternalSpace.pauliScalarCoefficient_pauliZ_conjugate` — Normalizes the scalar coordinate under conjugation by the z Pauli matrix.
- `InternalSpace.pauliVectorCoefficient_eq_half_trace` — Identifies each vector coordinate with its normalized trace pairing, shared by duality, entry formulas and affine reconstruction.
- `InternalSpace.pauliVectorCoefficient_one` — Expresses the vanishing of every vector coordinate on the scalar basis element.
- `InternalSpace.pauliVectorCoefficient_pauliBasis` — Computes the Kronecker pairing of vector coordinates with the Pauli basis for arbitrary axes.
- `InternalSpace.pauliVectorCoefficient_pauliZ_conjugate` — Normalizes conjugation by the z Pauli matrix to a sign reversal of the two in-plane vector coordinates.
- `InternalSpace.trace_four_antisymmetric_eq_xz_plane_transverse_minors` — Separates the transverse minors of the four-factor antisymmetric trace under explicit planar constraints.
- `InternalSpace.trace_parity_antisymmetric_xz_eq_transverse_minors` — Reduces the parity-conjugated trace for a symmetric middle matrix without imposing Hermiticity or a model-specific Green function.
- `LinearPMap.IsFormalAdjoint.im_inner_self_apply_eq_zero` — Reality of the quadratic form follows from symmetry alone without maximality or completeness.
- `LinearPMap.boundedEvolution_continuous` — Operator-norm continuity holds for every bounded generator, without a self-adjointness hypothesis or restriction to individual vectors.
- `LinearPMap.boundedEvolution_mem_unitary` — Self-adjointness certifies unitarity in the operator algebra and supplies the bundled unitary group together with its norm-preservation law.
- `LinearPMap.cayleyTransform_adjoint` — Conjugating the spectral parameter identifies the adjoint of the Cayley transform.
- `LinearPMap.cayleyTransform_shift_apply` — The action on shifted domain vectors characterizes the Cayley transform without expanding a bounded inverse.
- `LinearPMap.inner_stoneEvolution_eigenvector` — Stationarity of bounded-observable expectations in an energy eigenvector requires no additional observable domain assumption.
- `LinearPMap.mem_domain_iff_stoneEvolution_differentiableAt_zero` — Differentiability of the orbit at zero characterizes the full domain of the self-adjoint generator rather than just a core.
- `LinearPMap.nonrealResolvent_apply_eq_laplace_integral` — The positive-time Laplace representation fixes the upper-half-plane phase and prefactor for the resolvent convention.
- `LinearPMap.nonrealResolvent_eq_resolvent_of_apply_eq` — The domain-level compatibility criterion identifies the partial-operator resolvent with the Banach-algebra resolvent.
- `LinearPMap.nonrealResolvent_sub_nonrealResolvent_apply` — The first resolvent identity fixes the sign and order of the product for the chosen shift convention.
- `LinearPMap.norm_stoneEvolution_apply_sub_le_domain` — The generator-domain orbit estimate gives a quantitative time bound in terms of the unbounded generator, stronger than continuity alone.
- `LinearPMap.resolvent_eq_integral_boundedEvolution_neg_time` — The lower-half-plane resolvent uses reversed evolution and positive imaginary prefactor, fixing the advanced transport sign convention.
- `LinearPMap.smul_sub_apply_nonrealResolvent` — The ambient-space right-inverse law carries domain membership for the unbounded operator and is used directly in resolvent evolution.
- `LinearPMap.stoneEvolution_apply_domain` — The generator intertwines with the unitary evolution on its domain, beyond mere invariance of the domain.
- `PolarRadialKernels.dotProduct_polarPoint2D` — Relates the Cartesian inner product of two arbitrary polar points to the relative angle used in Fourier inversion.
- `PolarRadialKernels.integral_polarFourierRadialPhase_harmonicCoefficients` — The axis-aligned reduction isolates the surviving cosine channels and the vanishing sine channels without a rotation argument.
- `PolarRadialKernels.integral_polarFourierRadialPhase_harmonicCoefficients_shifted` — The rotated reduction computes the full first and second angular coefficients at an arbitrary observation angle for the inverse Fourier transform.
- `PolarRadialKernels.polarFourierHarmonicEnergy_hasDerivAt` — The finite-radius derivative of the quadratic harmonic combination isolates the zeroth-minus-second channel, including at the origin.
- `PolarRadialKernels.polarFourierRadialPhase_hasDerivAt` — The angular derivative of the phase fixes the integration-by-parts sign for the division-free harmonic recurrence.
- `PolarRadialKernels.polarFourierRadialPhase_hasDerivAt_radius` — Provides the radial phase derivative at all real radii, including zero, independently of any angular weight or integrability condition.
- `QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D.heisenberg_localization_eq_symmetrized_velocity` — The symmetrized velocity with the derivative of a Schwartz localizer gives the exact current operator on the common invariant domain.
- `QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D.heisenberg_position_eq_velocity` — The Heisenberg derivative of position agrees with velocity on Schwartz space without asserting an equality of unbounded L² operators.
- `QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D.lie_schrodinger_localization_eq_kinetic` — A temperate potential drops out for any pointwise multiplier preserving Schwartz space, independently of a derivative formula.
- `QuantumMechanics.SingleParticle.Continuum.SchwartzSchrodinger1D.positionOperator_apply` — The position map evaluates by coordinate multiplication without requiring the coordinate itself to decay at infinity.
- `QuantumMechanics.SingleParticle.Continuum.continuumH2Laplacian1D_schwartz_toLp` — Identifies the distributional H² Laplacian on Schwartz vectors with the classical Laplacian in L², without an adjoint-domain assumption.
- `QuantumMechanics.SingleParticle.Continuum.continuumH2LaplacianPMap1D_isSelfAdjoint` — Establishes self-adjointness on the full H² domain, not only symmetry on Schwartz test functions.
- `QuantumTheory.ConservationLaw.dipoleDerivative_add_smul_one` — Identifies the exact operator shift of the dipole derivative with the displaced total source before applying any measurement.
- `QuantumTheory.ConservationLaw.dipoleDerivative_eq_current` — Requires a differential current representation to identify the dipole derivative with the current on an exact differential.
- `QuantumTheory.ConservationLaw.dipoleDerivative_eq_transport_add_sourceMoment` — Names the conventional transport and the source moment of the dipole derivative separately, without assuming local conservation or origin invariance.
- `QuantumTheory.ConservationLaw.finiteBondTransport_swap` — Expresses bond reversal antisymmetry independently of any completeness or orthogonality assumptions on sites.
- `QuantumTheory.ConservationLaw.heisenbergDerivation_apply` — Normalizes the Heisenberg generator on an observable to the scaled commutator with the Hamiltonian.
- `QuantumTheory.ConservationLaw.heisenbergDerivation_localized_add_sum_bondTransport` — Gives the finite-site continuity equation with a localized source, including torque from hopping.
- `QuantumTheory.ConservationLaw.map_heisenbergDerivation` — Intertwines the Heisenberg generators under Lie homomorphisms without requiring preservation of associative products.
- `QuantumTheory.ConservationLaw.sum_finiteBondTransport_eq_neg_influx` — Fixes the outgoing sign relative to current influx using only a resolution of the identity.
- `QuantumTheory.LinearResponse.adiabaticCosineSource_at_observation` — The cosine quadrature is normalized to unit drive at the observation time.
- `QuantumTheory.LinearResponse.adiabaticFrequencyDomainSusceptibility_zero_frequency` — The zero-frequency transform identifies the damped causal integral without assuming a limit as the switching rate vanishes.
- `QuantumTheory.LinearResponse.adiabaticFrequencyPhase_eq_cosine_add_I_sine` — The complex phase determines both real source quadratures with their relative sign and delayed time argument.
- `QuantumTheory.LinearResponse.adiabaticFrequencyPhase_zero_frequency` — The zero-frequency phase normalizes to pure exponential damping, not a zero-rate phase.
- `QuantumTheory.LinearResponse.adiabaticFrequencyPhase_zero_time` — At zero lag the phase is one independently of damping, fixing the initial term in the derivative transform.
- `QuantumTheory.LinearResponse.adiabaticFrequencySusceptibilityIntegrand_eq_zero_of_neg` — Negative lag annihilates the entire switched integrand for all frequencies and rates by causality.
- `QuantumTheory.LinearResponse.adiabaticFrequencySusceptibilityIntegrand_zero_frequency` — The zero-frequency integrand retains the damping factor and the causal kernel before integration.
- `QuantumTheory.LinearResponse.adiabaticSineSource_at_observation` — The sine quadrature vanishes at the observation time independently of frequency and damping.
- `QuantumTheory.Models.KronigPenney.BandEdgeData.abs_discriminant_eq_one` — Stationarity at nonzero period forces saturation of the allowed-band discriminant bound.
- `QuantumTheory.Models.KronigPenney.BandEdgeData.curvature_eq` — Expresses band curvature directly in terms of the discriminant slope and Bloch phase, independently of effective mass.
- `QuantumTheory.Models.KronigPenney.BandEdgeData.curvature_ne_zero` — Rules out a flat smooth stationary edge under the local Bloch relation and nonzero period.
- `QuantumTheory.Models.KronigPenney.BandEdgeData.discriminantSlope_ne_zero` — Provides the nonzero discriminant derivative required to divide the band-edge identity without an extra regularity hypothesis.
- `QuantumTheory.Models.KronigPenney.oneCellTransfer_det` — Establishes unimodularity of a full well–barrier cell from nonzero wave numbers alone, without a regular energy-domain witness.
- `QuantumTheory.Models.KronigPenney.regionTransfer_det` — Gives the determinant invariant of a single constant-potential segment, independent of cell geometry.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.finiteBroadeningPair_sxx` — Canonical simp rule for the normalized longitudinal coordinate of the finite-regulator tensor.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.finiteBroadeningPair_sxy` — Rotational closure identifies the finite-regulator Hall projection with ordered xy, fixing the orientation of the measured coordinate.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.tendsto_finiteBroadeningPair_sxx_broadening_zero` — The longitudinal scaling coordinate converges to its fixed-positive-disorder boundary under the Born regularity hypotheses.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.tendsto_finiteBroadeningPair_sxy_broadening_zero` — The normalized Hall coordinate converges at fixed positive disorder using the ordered xy projection, before any weak-disorder limit.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.tendsto_zeroBroadeningPairAtDisorder_sxy_disorder_zero` — The one-sided weak-disorder limit of the boundary Hall coordinate gives the normalized non-crossing conductivity.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.zeroBroadeningPairAtDisorder_sxx` — Canonical simp rule for the longitudinal boundary at a free disorder strength, independent of any limiting argument.
- `QuantumTheory.Models.MassiveDirac.AheScalingParameters.zeroBroadeningPairAtDisorder_sxy` — Identifies the Hall projection of the zero-broadening tensor with its ordered xy boundary at arbitrary disorder.
- `QuantumTheory.Models.MassiveDirac.continuumBornRetardedAdvancedPauliXRadialIntegrand_y_massless` — The massless transverse kernel vanishes before radial integration, fixing the pointwise simplification boundary.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedInPlaneK2_eq_realLorentzian` — Identifies the finite-broadening traceless in-plane current with its real Lorentzian radial integral before any change of variables or on-shell limit.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceAngularTraceIntegral_eq_radialCoefficient` — Reduces the finite-broadening angular trace at arbitrary measured and source directions, retaining both bare same-side terms in addition to the dressed mixed rung.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yx_eq_neg_xy` — Fixes the Hall sign of the full momentum integral under exchange of measured and source axes before conductivity normalization.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceMomentumIntegral_yy_eq_xx` — Establishes equality of the two longitudinal momentum integrals at finite cutoff and broadening without imposing a clean limit.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornPolarGreenIntegralOfRegulator_eq` — The full polar integral fixes the radial Jacobian and angular factor 2π before the disorder and momentum-measure prefactors are applied.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_x_eq_arctan_normalized` — The finite-cutoff arctangent formula separates the normalized longitudinal coefficient from the later weak-disorder limit.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient_y_massless` — The integrated transverse coefficient vanishes for every cutoff at zero mass, independently of any transport limit.
- `QuantumTheory.Models.MassiveDirac.finiteRadialCleanInterbandBastinPairIntegral_eq_energyShell` — Converts the clean radial Bastin pair at finite momentum cutoff to a positive-energy shell integral with lower endpoint equal to the absolute mass.
- `QuantumTheory.Models.MassiveDirac.pointwiseEigenbasisData_energy` — Canonical simp projection from pointwise spectral data to the physical signed band energy away from degeneracy.
- `QuantumTheory.Models.MassiveDirac.pointwiseEigenbasisData_hamiltonianDerivative` — Identifies each Hamiltonian derivative in pointwise Berry data with the corresponding bounded model velocity operator.
- `QuantumTheory.Models.MassiveDirac.radialCleanInterbandBastinPairLimitDensity_eq_energyDensity_mul_deriv` — Identifies the pointwise momentum Jacobian with the positive-energy density times the radial dispersion derivative for nonzero mass, before integration.
- `QuantumTheory.Models.MassiveDirac.star_finiteCutoffContinuumBornSelfEnergy` — The finite-cutoff self-energy adjoint exchanges the two physical spectral sides for nonzero broadening without assuming a zero-width limit.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornDysonGaussianCrossedK2_offShell_width_integral_zero` — Controls the undressed second-harmonic tail for arbitrary regulator trajectories with vanishing width and uniform separation from the moving shell.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.average_const` — Canonical simp rule for a constant disorder family: the ensemble supplies the normalization proof required by the generic weighted average.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.averagedOperatorInsertion_eq_mean_add_connected` — Decomposes an arbitrary ordered operator insertion into mean and covariance terms without a Green-function specialization.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.norm_connectedTwoGreenInsertion_le_uniformPotential_sq` — Bounds exact connected disorder covariance quadratically at independent nonzero signed regulators without assuming a centered potential or ladder closure.
- `QuantumTheory.Transport.continuous_regularizedStredaSurfacePrimitiveOperatorDerivative_energy` — Continuity of the operator derivative at fixed positive broadening is the regularity input for the traced surface primitive, without any zero-width limit.
- `QuantumTheory.Transport.hasDerivAt_regularizedStredaSurfacePrimitiveOperator` — The scaled surface primitive has the ordered product derivative with the minus-one-half convention before any trace or finite-dimensional restriction.
- `QuantumTheory.gibbsOp_fixed_of_hamiltonian_fixed` — Functional calculus transports Hamiltonian symmetry to the unnormalized Gibbs operator without finite dimensionality or trace normalization.
- `QuantumTheory.gibbsState_op_fixed_of_hamiltonian_fixed` — Normalized Gibbs density invariance supplies the finite-dimensional symmetry input for conductivity without assuming a nondegenerate spectrum.
- `SecondQuantization.Bosonic.completedQuarticInteractionDomain_dense` — Establishes density of the exact common domain via a shared core, not by assuming intersections of dense domains are dense.
- `SecondQuantization.Bosonic.completedQuarticInteractionOn_algebraicCore` — Recovers the algebraic interaction on the core for arbitrary finite support and complex coupling coefficients.
- `SecondQuantization.Bosonic.completedQuarticInteractionOn_domain` — Normalizes the domain of a finite quartic interaction to the intersection of the supported vertex domains, independent of the couplings.
- `SecondQuantization.Bosonic.completedQuarticVertexOperator_algebraicCore` — Identifies the ordered product of four unbounded ladder maps on the finite-support core with its algebraic vertex.
- `SecondQuantization.Bosonic.completedQuarticVertexOperator_denseDomain` — Establishes density on the exact iterated composition domain of an individual quartic vertex without assuming bounded ladders.
- `SecondQuantization.Common.dysonEvolution_eq_ordered_exp` — Identifies interaction-picture evolution with the ordered free and interacting exponentials for every nonnegative imaginary time, before thermal cancellation.
- `SecondQuantization.Common.externalInsertionEventShuffleOfOrder_lt_iff` — For arbitrary event sizes and order, comparing slots of distinct events is equivalent to comparing their event indices, independently of their within-block positions.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerBondContact_zero_charge` — The zero-charge simp rule eliminates the Peierls contact on the dimer even with nonzero hopping.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerBondCurrent_zero_charge` — The zero-charge simp rule eliminates dimer current independently of hopping strength.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerContact_zero_hopping` — With hopping absent the dimer contact normalizes to zero without taking a frequency limit.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerCurrent_selfAdjoint` — The oriented unit-charge bond defines a self-adjoint observable on the full dimer Fock space.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerCurrent_zero_hopping` — The dimer current normalizes to zero when hopping is switched off.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerHamiltonian_eq_hoppingAmplitudes` — The two matrix units of the bounded Hamiltonian recover the corresponding hopping amplitudes.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerHamiltonian_one_apply_antibonding` — Determines the positive-energy eigenvalue of the symmetric one-particle dimer state independently of the scalar spectral table.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerHopping_hasHermitianAmplitudes` — Hermitian one-particle amplitudes certify the conjugate hopping convention for arbitrary complex hopping.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerTable_contact_from_operator` — Identifies the occupied conductivity-table contact with the action of the full-Fock Peierls contact on the bonding state.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerTable_current_one_zero_from_operator` — Fixes the reverse current transition coefficient from the occupied bonding state to the antibonding state in the Lehmann table.
- `SecondQuantization.Fermionic.Validation.twoSiteDimerTable_current_zero_one_from_operator` — Fixes the forward current transition coefficient from the antibonding state to the bonding state in the Lehmann table.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmarkTable_contact_from_operator` — Identifies the gapped conductivity table contact with the normalized ground-state Peierls expectation of −4/5.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmarkTable_current_one_zero_from_operator` — Checks the reversed transition’s negative imaginary sign directly against the normalized operator matrix element.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmarkTable_current_zero_one_from_operator` — Checks the positive imaginary transition entry against the normalized ground-to-excited current matrix element.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmark_conductivity_zero_one` — Provides the exact gapped finite-conductivity benchmark of 16/145 at zero frequency and unit broadening.
- `SecondQuantization.Fermionic.Validation.twoSiteGappedBenchmark_lehmannResponse_zero_one` — Separates the exact gapped Lehmann response of 20/29 from contact and volume normalization at unit broadening.
- `SecondQuantization.Fermionic.bilinearObservableDysonCoefficient_eq_four_fields` — The finite-order integral reduces to four elementary fields using local boundedness, with no convergence hypothesis on the Dyson series.
- `SecondQuantization.Fermionic.bilinearObservableDysonSeries_eq_four_fields` — Identifies the formal series of independently integrated coefficients with the kernel-weighted four-field formal series.
- `SecondQuantization.Fermionic.bilinearObservableTimedEventProduct_eq_four_fields` — Expands both full bilinear kernels into four ordered elementary fields at the operator level before applying an expectation.
- `SecondQuantization.Fermionic.completedExterior_map_denseRange` — The dense exterior realization transfers a one-particle core to a Fock core without a source norm.
- `SecondQuantization.Fermionic.completedFockUnitaryGroup_apply_continuous` — Supplies strong continuity of the lifted one-parameter group in the bounded-operator unitary representation used by linear response.
- `SecondQuantization.Fermionic.completedFockUnitary_joint_continuous` — Gives joint continuity for arbitrary strongly continuous one-particle families without norm continuity.
- `SecondQuantization.Fermionic.completedFockUnitary_refl` — The identity law fixes the normalization of the lift on the entire completed Fock space.
- `SecondQuantization.Fermionic.completedFockUnitary_trans` — Functoriality fixes the order of lifted unitary composition, independently of one-parameter groups.
- `SecondQuantization.Fermionic.componentExternalOrderSign_eq_of_blockOrder` — The physical diagram supplies even external counts for all components, including vacuum components, without an extra parity assumption.
- `SecondQuantization.Fermionic.componentExternalOrderSign_eq_one_of_allExternalVerticesConnected` — A single component containing all external vertices has trivial fermionic regrouping sign even with disconnected vacuum pieces.
- `SecondQuantization.Fermionic.componentExternalOrderSign_eq_supportedParts` — The sign reduces to the supported-component inversion sum without assuming vacuum freedom or a special placement of vacuum blocks.
- `SecondQuantization.Fermionic.connectedBilinearObservableDysonSeries_eq_partitionSum` — Subtracting the product of one-observable moments removes the separated partition rather than imposing full four-field connectivity.
- `SecondQuantization.Fermionic.connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum` — The finite positive-time transition sum separates the occupied initial mode from the unoccupied final mode before Fourier integration.
- `SecondQuantization.Fermionic.connectedCorrelation_bilinearObservableInsertion_eq_green_product_of_gt` — The strictly ordered connected free bubble fixes the overall minus sign and the opposite orientations of the two propagators.
- `SecondQuantization.Fermionic.externalFieldFamilyChemicalPotentialFactor_pairedObservable` — Cancellation of chemical-potential phases follows from equal creation and annihilation times within each neutral observable.
- `SecondQuantization.Fermionic.externalInsertionMixedTimeOrderedVertexComp_eq_pairedObservableProduct` — Stable block order makes exchange of the two even events sign-free, including at coincident times.
- `SecondQuantization.Fermionic.externalPartitionOrderSign_eq_of_blockOrder` — Even source blocks make the regrouping parity independent of block order on an arbitrary external subset.
- `SecondQuantization.Fermionic.externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree` — Identifies the partition source sign with the physical graph sign for vacuum-free Wick diagrams by matching occupied external slots.
- `SecondQuantization.Fermionic.externalPartitionSourceSign_eq_one_of_separated` — Order separation together with even block sizes forces positive source sign; interleaved even blocks need not have positive sign.
- `SecondQuantization.Fermionic.grandCanonicalFreeGreenFunction_of_gt_self` — The later annihilation branch carries the negative unoccupied weight with physical Hamiltonian evolution, excluding equal time.
- `SecondQuantization.Fermionic.grandCanonicalFreeGreenFunction_of_lt_self` — The earlier annihilation branch carries the positive occupied weight after the fermionic exchange, excluding equal time.
- `SecondQuantization.Fermionic.grandCanonicalFreeGreenFunction_of_ne` — Distinct modes have vanishing free propagator at arbitrary times, including the symmetric equal-time prescription.
- `SecondQuantization.Fermionic.mem_toggleOccupation` — Normalizes membership of the toggled mode to the complement of its original occupancy.
- `SecondQuantization.Fermionic.normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries` — Identifies the normalized one-observable moment with its physical vertex expansion before any two-observable subtraction.
- `SecondQuantization.Fermionic.particleNumberSector_nonempty_iff_card` — The finite-mode Pauli bound is both necessary and sufficient for the sharp particle-number sector to be nonempty.
- `SecondQuantization.Fermionic.particleNumber_insertOccupation_of_not_mem` — Creation on an empty mode raises the particle-number grade by exactly one, without an ordering assumption.
- `SecondQuantization.Fermionic.particleNumber_removeOccupation_of_mem` — Annihilation on an occupied mode lowers the grade by one in a subtraction-free form.
- `SecondQuantization.Fermionic.partitionFunctionNormalizedBilinearObservableDysonSeries_eq_vacuumFree` — Partition-function normalization removes vacuum components but retains distinct externally supported components.
- `SecondQuantization.Fermionic.toggleOccupationEquiv_apply` — The canonical application rule reduces the occupation permutation to a single-mode toggle for the completed signed operator.

- `AngularHarmonics.fullAngleCosineMoment_even_factorial` — Gives the closed factorial evaluation of every even full-period cosine moment independently of Fourier normalization.
- `AngularHarmonics.fullAngleCosineMoment_norm_le` — Bounds every full-period cosine moment uniformly by the length of the angular interval.
- `AngularHarmonics.fullAngleCosineMoment_odd` — Canonical simp boundary for all odd powers of cosine integrated over a full revolution.
- `AngularHarmonics.fullAngleCosineMoment_one` — Normalizes the first full-angle moment to zero without requiring a syntactic odd-power index.
- `BesselFormal.besselFormalH0_coeff_succ` — Gives the inhomogeneous harmonic coefficient recurrence independently of analytic convergence.
- `BesselFormal.besselFormalH0_frobenius` — Identifies the harmonic correction as a particular solution of the inhomogeneous Frobenius equation.
- `BesselFormal.besselFormalH1_coeff` — Computes every order-one harmonic coefficient from the order-zero correction and the factorial coefficient.
- `BesselFormal.besselFormalH1_derivative_relation` — Relates the formal first-order correction to the derivative of the zeroth-order series without differentiating an analytic sum.
- `BesselFormal.besselFormalJ0H0H1_harmonicIdentity` — Supplies the normalized formal three-series identity before any analytic evaluation.
- `BesselFormal.besselFormalJ0H0_wronskian` — Fixes the Frobenius Wronskian invariant at one independently of the analytic Bessel functions.
- `BesselFormal.besselFormalJ0_coeff_succ` — Gives the normalized factorial recurrence in the formal series ring without an analytic summability hypothesis.
- `BesselFormal.besselFormalJ0_frobenius` — Identifies the factorial series as a solution of the homogeneous Frobenius equation.
- `BesselHypergeometric.besselJ_nat_ofReal_re` — Reality on the real axis permits the natural-order complex Bessel function to be used in real radial moment estimates.
- `BesselHypergeometric.regularizedHGFun_zero_singleton_nat_hasDerivAt` — The lower-parameter shift differentiates the regularized hypergeometric function at every complex argument, including zero.
- `BesselSecondKind.besselY0HarmonicCorrection_zero` — The canonical zero-argument simp rule concerns only the analytic correction, not the singular second-kind function.
- `BesselSecondKind.norm_besselY0HarmonicTerm_le_expTerm` — A pointwise factorial majorant for the order-zero harmonic term is stronger than convergence and controls individual truncation terms.
- `BesselSecondKind.norm_besselY1HarmonicTerm_le_two_expTerm` — The order-one harmonic term has a two-exponential majorant with the adjacent factorial normalization.
- `BesselSecondKind.summable_besselY0HarmonicTerm` — The order-zero analytic correction converges absolutely for all complex arguments independently of the logarithm branch.
- `BesselSecondKind.summable_besselY1HarmonicTerm` — The order-one harmonic correction is absolutely summable even at the origin, separately from the singular pole.
- `Combinatorics.FamilySlotShuffleTo.blockInversionCount_eq_of_blockSlotSet` — Pairwise counts depend only on occupied ambient sets, even across families with different local slot types.
- `Combinatorics.FamilySlotShuffleTo.blockInversionCount_eq_zero_of_size_zero` — An empty block contributes zero in either orientation, independently of the chosen support.
- `Combinatorics.FamilySlotShuffleTo.castTotalEquiv_orderedBlockInversionCount` — Transports the ordered inversion count across equal ambient sizes without changing the block order.
- `Combinatorics.FamilySlotShuffleTo.eq_of_same_owner` — Shows that blockwise monotonicity recovers the entire shuffle from slot ownership alone.
- `Combinatorics.FamilySlotShuffleTo.nonempty_iff_sum` — Characterizes exactly when named block sizes admit a shuffle of a prescribed total, including zero-size blocks.
- `Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_eq_of_blockSlotSet` — Reindexing blocks by occupied positions and preserving order identifies the total inversion count without dependent casts.
- `Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_eq_sum_offDiag` — Reduces the ordered sum to a supplied support while permitting zero-sized blocks inside it.
- `Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_eq_zero_of_subsingleton` — A subsingleton family has zero inter-block inversions irrespective of its slot count.
- `Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers` — Even leg fibers preserve external inversion parity under an explicit prefix and vertex comparison law.
- `Combinatorics.FamilySlotShuffleTo.sum_fixedSizeOwner_integral_eq_prod` — Expresses the ordered-simplex product as a sum over prescribed-size owner assignments, including zero-size blocks.
- `Combinatorics.PairingOn.exists_marked_mem_componentBlock_withoutPair` — A component incident to one end of a cut contains a marked vertex whenever unmarked arities are even, without a bound on marked arity.
- `Combinatorics.PairingOn.odd_card_legs_componentBlock_withoutPair` — A component containing exactly one cut endpoint has an odd original leg count, independent of vertex arities.
- `Combinatorics.PairingOn.preconnected_withoutPair_iff_marked_connected` — Characterizes cut preconnectedness by mutual reachability of marked vertices under even unmarked arities, independently of the number of marked vertices.
- `Combinatorics.PairingOn.preconnected_withoutPair_iff_reachable_endpoints` — Tests whether cutting a single partner orbit preserves preconnectedness by reachability of its endpoints, including parallel pairs and loops.
- `Combinatorics.PairingOn.reachable_partner_withoutPair` — A surviving pair connects its endpoints after a cut even when both legs project to one vertex.
- `Combinatorics.PairingOn.vertexGraph_adj_iff_of_leg_inclusion` — Incidence-preserving leg inclusion induces precisely the ambient adjacency under a local coverage condition.
- `Combinatorics.PairingOn.vertexGraph_componentBlock_partner` — A partner orbit lies in a single component block, providing the split criterion for external insertion diagrams.
- `Combinatorics.PairingOn.vertexGraph_eq_withoutPair_sup_edge` — Reconstructs the projected graph from a single partner-orbit cut by adjoining its projected edge without discarding parallel pairs.
- `Combinatorics.SlotShuffle.sdiffLeftSlots_orderEmbOfFin` — The complement enumeration recovers right slots in increasing order, independently of the particular perturbation integrand.
- `Combinatorics.assembleFamilyOrderOfSize_ambientRelabel` — Identifies the induced change of global order under ambient relabeling while all local orders stay fixed.
- `Combinatorics.assembleFamilyOrderOfSize_slot` — Recovers a fiber vertex at its shuffled global slot without a finite family index or ambient finiteness assumption.
- `Combinatorics.familyOrderDecompositionEquivOfSize_owner` — Recovers the original block label of an ambient vertex from the inverse shuffle after decomposition.
- `Combinatorics.familyOrder_eq_of_strictMono` — Characterizes the induced local order uniquely by increasing ambient slots, independently of the implementation of sorting.
- `Combinatorics.permutationSum_univ_eq_sum_perm` — Identifies the full-support moment with the unrestricted permutation sum at arbitrary exchange weight, independently of its orbit decomposition.
- `Combinatorics.sign_relative_eq_pow_orderedFamilyInversions` — Splits the sign into within-block and between-block factors assuming only ordered source blocks, with no order required on the target or local slots.
- `Combinatorics.sum_familyShuffles_eq_sum_fixedSizeOwners` — Reindexes arbitrary weights over monotone shuffles as a sum over assignments with specified fiber sizes.
- `Combinatorics.sum_leftSlotSet` — Reindexes sums over fixed-cardinality supports by order-preserving shuffles for arbitrary additive commutative monoids.
- `Combinatorics.sum_order_orderedSimplexIntegral_eq_mul_prod_sum_familyOrders` — Factors integrated weights over arbitrary finite fiber orders, allowing empty fibers and fixed external times in the integrands.
- `Dyson.coeff_one` — Fixes the negative interaction integral as the first coefficient before inserting a scalar coupling.
- `Dyson.coeff_zero` — Canonical normalization of the uncoupled zeroth Dyson coefficient to the algebra unit at every time.
- `Dyson.continuous_coeff` — Continuity holds at every finite order without a completeness assumption or a global interaction bound.
- `Dyson.evolution_neg_neg` — Simultaneous reversal of the interaction and coupling preserves the series without a separate summability hypothesis.
- `Dyson.hasDerivAt_evolution_linear_coupling_zero_of_bound` — Identifies the first variation at zero for real perturbation parameters and complex coupling slopes using the bounded interaction estimate.
- `Dyson.integral_mul_majorant` — Integrating the scalar bound advances the factorial majorant exactly one order, including oriented time intervals.
- `Dyson.majorant_nonneg` — Certifies nonnegativity of every factorial bound at nonnegative times and interaction scales.
- `Dyson.majorant_zero` — Canonical zeroth-order normalization of the scalar factorial majorant independently of the bound and time.
- `Finpartition.partFamily_heq_of_eq` — Transports dependent block families across equal partitions in both permutation and vertex-diagram reconstruction.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.exists_int_trace_pointGroup` — Point-group trace integrality follows from the translation lattice in arbitrary finite rank, independently of planar bounds.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.exists_int_trace_pointGroup_bounded` — Restricts the planar trace to the five integral values from minus two to two without assuming a rotation.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.finite_pointGroup` — The crystallographic point group is finite in any finite dimension for a full discrete translation lattice.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.pointGroupLatticeRepresentation_injective` — Faithfulness of the integral lattice action lets point-group elements be distinguished using lattice data alone.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.pointGroup_crystallographic_restriction` — Restricts all planar crystal point-group orders, including orientation-reversing elements, to the crystallographic possibilities.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.pointGroup_rotation_power_of_det_one` — Provides the allowed powers of determinant-one planar symmetries separately from the reflection argument.
- `LeanCondensedMatter.Crystal.AtomicConfiguration.pointGroup_trace_bounds` — Bounds the planar isometry trace without assuming periodicity or choosing a translation-lattice basis.
- `LinearPMap.eq_of_stoneEvolution_eq` — Equality of the full Stone evolutions determines the unbounded self-adjoint generators, including their domains.
- `LinearPMap.integrableOn_exp_smul_stoneEvolution_Ioi` — Upper half-plane damping makes the positive-time Stone orbit Bochner integrable for every vector, without domain membership.
- `LinearPMap.integrableOn_exp_smul_stoneEvolution_neg_Ioi` — Lower half-plane damping makes the reversed Stone orbit Bochner integrable on the positive half-line.
- `LinearPMap.stoneEvolution_joint_continuous` — Joint continuity allows simultaneous variation of time and vector on the whole Hilbert space, not merely one fixed orbit.
- `Lorentzian.integral_weight_mul_spectralKernel_of_ae_eq_const_on` — Factors a weight constant almost everywhere on a translated window without requiring a pointwise identity.
- `Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel` — Retarded-minus-advanced subtraction fixes the negative imaginary sign and the factor of two at nonzero width.
- `Lorentzian.inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel` — The detuned Laplace sum yields twice the real spectral kernel, including the totalized zero-rate case.
- `Lorentzian.norm_const_mul_integral_le_mul_pi_of_spectralKernel_bound` — Bounds a complex prefactor times a symmetric integral by the full Lorentzian mass independently of the window.
- `Lorentzian.norm_width_mul_integral_offShell_le` — Quantifies suppression away from the resonance at arbitrary signed width without assuming integrability of the weight.
- `Lorentzian.tendsto_arctan_neg_div_broadening` — Fixes the negative half-mass boundary when the offset lies below the center and broadening approaches zero from above.
- `Lorentzian.tendsto_width_mul_integral_offShell_zero` — Gives off-shell vanishing for parameter-dependent weights and offsets under eventual uniform separation.
- `Matrix.gram_basisSwap_iff` — Equates basis-swap symmetry with equal squared lengths without claiming a complete Bravais classification.
- `Matrix.gram_companion_iff` — Characterizes congruence invariance for the full companion family without requiring a reduced lattice or metric positivity.
- `Matrix.gram_fixedFirst_reflection_relation` — Extracts the shear coefficient of an integral reflection fixing the first vector without assuming a symmetric or reduced form.
- `Matrix.gram_reduced_fixedFirst_reflection_bound` — Uses Gauss size reduction to bound the integral shear of a fixed-first reflection between minus one and one.
- `Matrix.gram_shearReflection_either_iff` — Characterizes the sign-independent Gauss edge using the two unit shear reflections.
- `Matrix.gram_shearReflection_iff` — Identifies the metric constraint of a specified shear reflection for arbitrary real shear.
- `Matrix.gram_shiftedConventionalCell_diagonal_iff` — Provides the exact index-two conventional-cell squared lengths on the positive size-reduction edge and the converse.
- `Matrix.gram_sixthTurn_either_iff` — Characterizes the sign-independent hexagonal metric condition by the two sixth-turn witnesses.
- `NormedSpace.exp_complex_smul_of_mul_cube_eq_neg` — The cubic relation gives the Rodrigues exponential in any complex Banach algebra, independently of a matrix realization.
- `NormedSpace.integral_exp_smul_eq_initial_of_hasDerivAt` — The exponentially weighted orbit integral recovers initial data without assuming a semigroup or an invertible generator shift.
- `POVM.effect_empty` — The empty event canonically normalizes to the zero operator, including in products of disjoint sharp effects.
- `POVM.effect_eq_of_vectorMeasure_eq` — Equality of all scalar vector measures determines event operators even on sets outside the measurable domain.
- `POVM.effect_nonmeasurable` — States the zero-extension convention for nonmeasurable events, distinct from a claim that their outer measure vanishes.
- `POVM.effect_univ` — Normalizes the full outcome space to the identity operator by diagonal extensionality.
- `POVM.map_effect` — Identifies the effect of a measurable event after relabeling with the original preimage effect.
- `POVM.vectorMeasure_apply` — Recovers the nonnegative extended-real event measure from a bounded effect without assuming a unit vector.
- `PVM.idempotent` — Sharp singleton effects are idempotent on arbitrary outcome spaces with measurable singletons.
- `PVM.orthogonal` — Distinct sharp singleton effects have zero product without a countability assumption.
- `PolarRadialKernels.polarFourierZerothAngularKernel_eq_tsum_moments` — Identifies the zeroth Fourier kernel with its real cosine-moment expansion before comparison with a special function.
- `PolarRadialKernels.polarFourierZerothMoments_summable` — Establishes absolute summability of the Fourier moment series for every real argument, independently of the Bessel identification.
- `PowerSeries.coefficientSum_C_mul` — Multiplication by a constant commutes with the total coefficient sum even for nonsummable coefficient sequences.
- `PowerSeries.coefficientSum_X_mul` — The vanishing constant coefficient makes the successor shift valid for the total sum even without convergence.
- `PowerSeries.coefficientSum_one` — The total coefficient sum of the unit series is one at every field element, independently of an evaluation homomorphism.
- `PowerSeries.egfCoeff_C_mul` — Extracts a left scalar from a factorial-scaled coefficient over any semiring using centrality of natural casts, without requiring the scalar to commute with the series.
- `PowerSeries.hasSum_coefficientSum_X_mul` — The successor shift supplies a new convergence witness for multiplication by X rather than just equality of total sums.
- `PowerSeries.hasSum_coefficientSum_mul` — Transfers formal multiplication to the Cauchy product under explicit norm summability and sum witnesses, without completeness of the coefficient field.
- `QuantumMechanics.SingleParticle.halfDensityPlanarRotationDerivative_eq_symmetrized` — The pointwise half-density derivative gives symmetric localization without assuming a globally unitary rotation action.
- `QuantumMechanics.SingleParticle.inversePlanarRotation_add` — The inverse-rotation addition law fixes pullback composition independently of the differential representation.
- `QuantumMechanics.SingleParticle.lie_orbitalAngularMomentum` — Expands the orbital commutator on a common algebraic domain without imposing commutation with position.
- `QuantumMechanics.SingleParticle.lie_orbitalAngularMomentum_of_commutes_position` — Isolates the two momentum commutators under position commutation, without requiring canonical momentum relations.
- `QuantumMechanics.SingleParticle.localPlanarRotationJacobian_eq` — Identifies the exact signed Jacobian for local inverse rotations, not merely its first variation.
- `QuantumMechanics.SingleParticle.orbitalAngularMomentum_apply` — Evaluates the alternating orbital observable on two arbitrary directions without choosing a metric or axial-vector identification.
- `QuantumMechanics.SingleParticle.orbitalAngularMomentum_eq_rotationDerivative` — Relates the oriented orbital generator to the pointwise inverse-rotation derivative under explicit Cartesian representation hypotheses.
- `QuantumTheory.Models.MassiveDirac.ScalarImpurityParameters.quadraticCleanLoopSelfEnergy_eq_finiteCutoffContinuumBornSelfEnergyOfRegulator` — Identifies the quadratic clean-loop coefficient with the Born self-energy under the density-times-strength-squared convention, excluding the linear mean potential.
- `QuantumTheory.Models.MassiveDirac.adoCrossedXBesselReference_tendsto_benchmark` — Isolates the reference X limit for any Bessel pair satisfying the stated Wronskian, without asserting a regulator limit.
- `QuantumTheory.Models.MassiveDirac.adoCrossedXConcreteBesselReference_integral_eq_endpoints` — Gives the finite-radius endpoint expression for the concrete Bessel series without a Wronskian premise.
- `QuantumTheory.Models.MassiveDirac.adoCrossedXConcreteBesselReference_tendsto_benchmark` — Evaluates the infinite-radius X reference with the concrete second-kind series and no assumption on a physical current block.
- `QuantumTheory.Models.MassiveDirac.adoEq18SkewBenchmark_neg_mass` — Checks mass reversal for the reconstructed skew numerator, distinguishing it from a printed expression missing the mass factor.
- `QuantumTheory.Models.MassiveDirac.adoNonCrossingSkew_mul_fullSkew_neg` — Establishes sign reversal of the skew contribution in the strict metallic regime, not of the total Hall conductivity.
- `QuantumTheory.Models.MassiveDirac.continuumBornUpperBandDampingEnergy_pos` — Strict metallicity and positive disorder give positive damping without identifying a lifetime.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_eq_x_add_psi` — Separates the two Gaussian crossed topologies in physical conductivity without absorbing either into the ladder contribution.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_zero_disorder` — Normalizes the entire crossed conductivity to zero at zero disorder without a weak-disorder limit.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_explicit_k0_k1_k2_moments_integral` — Expresses the regulated Psi contribution in K0, K1 and K2 Fourier moments without removing either cutoff.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_real_minor_radial_integral` — Gives the real-minor Psi kernel with its fixed negative sign, independently of any statement that the integral vanishes.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_transverse_radial_integral` — Keeps the Hermitian-conjugate partner explicit in the transverse Pauli representation of the regulated Psi contribution.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_im` — The imaginary part of the normalized Psi contribution vanishes without asserting cancellation of its real part.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_explicit_k0_k1_k2_moments_integral` — Expresses the regulated X contribution in K0, K1 and K2 Fourier moments with the signed Green radius and physical measure.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_zero_disorder` — Normalizes the regulated conductivity of either crossed topology to zero when the two explicit disorder correlators vanish.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliScalarCoefficient` — Identifies the scalar first-cosine coefficient of each source directly from the pointwise current matrix before radial integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_diagonal_harmonics` — Separates the isotropic and traceless Fourier channels by summing and subtracting the two diagonal kernels at fixed cutoff.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_y_zero_eq_neg_x_one` — Exchanges the source and transverse Pauli axes with a minus sign already at kernel level, independently of convergence.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius` — Reversing signed radius conjugates by the mass Pauli matrix with the additional minus sign from the current insertion.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_sourceRotation` — Rotating the spatial argument mixes the two source directions and conjugates the spinor block under explicit regulator hypotheses.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq` — The radial-axis specialization identifies the real-space block with its axial form without imposing invertibility of the regulator.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace` — Projects any rotation-covariant crossed trace onto the antisymmetric radial tensor with the exact polar Jacobian and angular normalization.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace_of_regulated` — Derives the finite-regulator angular reduction from Green and current covariance without assuming model rotation as an extra hypothesis.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_psi_im` — The finite-radius Psi integral has zero imaginary part independently of any regulator limits or radial reduction.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_polarPoint2D_eq_radial_tensor` — Expresses the full angular dependence of the crossed kernel via the radial tensor, before any angular integration.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornEffectiveEnergyMass_cutoff_invariant` — Identifies the cutoff-independent energy–mass combination without claiming a renormalized Green function.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornRetardedUpperBandFermiProjection_eq` — The upper-band trace fixes the scalar and mass-channel projection weights at nonzero broadening, including the band edge.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornSelfEnergyCoefficient_no_finite_uv_limit` — Rules out a finite complex ultraviolet limit for a physical Born coefficient with nonzero normalization.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_z_balance` — Expresses the exact scalar and z channel balance at finite cutoff before either ultraviolet or regulator limits.
- `QuantumTheory.Models.MassiveDirac.finiteCutoffContinuumBornSelfEnergyCoefficient_z_zero_mass` — Canonical massless simplification of the z self-energy at every finite cutoff for either causal side.
- `QuantumTheory.Models.MassiveDirac.gaussianHallBenchmark_neg_mass` — Expresses oddness under mass reversal of the full Gaussian Hall benchmark, independently of the skew component.
- `QuantumTheory.Models.MassiveDirac.intrinsic_sideJumpType_adoEq18SkewBenchmark_sum_eq_gaussianBenchmark` — Reconstructs the Hall benchmark from intrinsic, side-jump and full skew terms rather than the non-crossing split.
- `QuantumTheory.Models.MassiveDirac.matrixOperator_finiteCutoffContinuumBornDysonGreenLoopMatrix_zero_disorder_eq` — Identifies the clean zero-disorder impurity loop with the finite-cutoff radial operator integral, including exactly one angular measure factor.
- `QuantumTheory.Models.MassiveDirac.nonCrossingHallConductivity_add_gaussianCrossedTarget_eq_gaussianBenchmark` — Specifies the aggregate crossed correction required by the full Hall benchmark without resolving its individual regulated diagrams.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornEffectiveEnergy_shift_normalized_re_atBot` — Transfers the normalized ultraviolet divergence to the bare minus effective spectral energy, fixing the Dyson sign.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornEffectiveMass_shift_normalized_re_atBot` — Transfers the normalized ultraviolet divergence to the effective minus bare mass under nonzero channel normalization.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornRetardedUpperBandFermiProjection_im_broadening_zero` — The unsimplified imaginary limit keeps the continuum measure explicit and does not require nonzero hbar.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornRetardedUpperBandFermiProjection_im_dampingEnergy` — The retarded self-energy approaches minus the physical Born damping at fixed cutoff before any ultraviolet limit.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_scalar_normalized_re_atBot` — Derives normalized scalar ultraviolet divergence from positive disorder and Planck constant and a nonzero spectral regulator.
- `QuantumTheory.Models.MassiveDirac.tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_z_normalized_re_atBot` — Derives normalized z-channel ultraviolet divergence for nonzero bare mass, excluding the massless cancellation.
- `QuantumTheory.Models.OrbitalRelaxation.evenQuarticCubature_coordinate_four` — Exact single-coordinate fourth moment of the finite cubature, independent of the Hamiltonian.
- `QuantumTheory.Models.OrbitalRelaxation.evenQuarticCubature_coordinate_sq_mul_coordinate_sq` — Exact mixed fourth moment for distinct coordinates, distinguishing it from the single-coordinate moment.
- `QuantumTheory.Models.OrbitalRelaxation.evenQuarticCubature_orbitalPolynomial` — The quartic mean isolates the axis-independent rate coefficient before invoking any matrix or kinetic closure.
- `QuantumTheory.Models.OrbitalRelaxation.orbitalHamiltonian_neg` — Momentum inversion leaves this anisotropic Hamiltonian invariant without imposing spherical symmetry.
- `QuantumTheory.Models.OrbitalRelaxation.orbitalHamiltonian_transpose` — Real symmetry holds for arbitrary independent diagonal and off-diagonal couplings.
- `QuantumTheory.Models.OrbitalRelaxation.orbitalRate_nonneg` — The conditional rate is nonnegative for nonnegative degree-two time without requiring strict positivity of any model coefficient.
- `QuantumTheory.Models.OrbitalRelaxation.t2gHamiltonian_spectral_decomposition` — The scaled longitudinal and transverse spectral decomposition remains valid at zero momentum without singular projectors.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.hamiltonian_isHermitian` — Certifies Hermiticity of the two-site Hamiltonian for arbitrary real crystal-field splitting and hopping.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.hopping_commutes_totalOrbital` — Orbital-preserving hopping commutes with the total internal moment independently of onsite torque.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.localOrbitalRotation_generator` — Derives the local angular momentum from the active full-angle spatial rotation while leaving the inactive block fixed.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.localTorque_zero_eq` — Evaluates the site-zero crystal-field torque with the explicit factor of twice the splitting.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.localTorque_zero_ne_zero` — Nonzero orbital splitting produces a nonzero local torque even without spin–orbit coupling.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.outgoingBondFlux_zero_eq_conventionalCurrent` — Identifies the outgoing orbital flux with the conventional charge-current product, not the torque-corrected dipole derivative.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.totalOrbitalEvolution` — The two bond fluxes cancel in total orbital evolution, leaving the sum of onsite torques.
- `QuantumTheory.Models.Parabolic2DEG.UsesCanonicalMomentumMeasure.mul_two_pi_eq_fullAngleMomentumMeasurePrefactor` — Under the explicit canonical measure hypothesis, full angular integration converts the stored normalization into the radial measure prefactor.
- `QuantumTheory.Models.Parabolic2DEG.angularIntegratedCurrentProduct_eq` — The angular contraction fixes the unnormalized factor π and diagonal selection rule for the two physical current vertices.
- `QuantumTheory.Models.Parabolic2DEG.currentComponent_polar` — The polar decomposition connects each Cartesian current to its first angular harmonic before any integration.
- `QuantumTheory.Models.Parabolic2DEG.currentOperator_eq_charge_smul_velocityOperator` — Canonical normalization of the bounded current vertex to the signed charge acting on the velocity operator.
- `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityComponent_eq_zero_of_ne` — The physical conductivity stays off-diagonally zero after applying the Kubo trace prefactor.
- `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityTensor_component` — Canonical component projection of the model conductivity tensor onto its normalized finite-cutoff response.
- `QuantumTheory.Models.Parabolic2DEG.finiteCutoffResponseComponent_eq_zero_of_ne` — The raw isotropic response vanishes for distinct directions before applying any conductivity prefactor.
- `QuantumTheory.Models.Parabolic2DEG.radialCurrentScale_eq` — Canonical radial vertex evaluates to signed charge times physical momentum divided by effective mass.
- `QuantumTheory.Models.RashbaExchange.antisymmetricCleanBastinPointResponse_rashba_zero` — Normalizes the full pointwise Hall projection to zero at zero Rashba coupling without taking a clean limit.
- `QuantumTheory.Models.RashbaExchange.antisymmetricCleanBastinPointResponse_swap` — Records the sign convention for exchanging the two vertices in the full pointwise Bastin Hall projection.
- `QuantumTheory.Models.RashbaExchange.antisymmetricCleanSurfaceHallPointKernel_self` — Canonical diagonal simplification of the antisymmetric surface kernel, independently of the energy-integrated response.
- `QuantumTheory.Models.RashbaExchange.finiteCutoffBastinConductivityTensor_component` — Reduces ordered tensor components to the physical Bastin conductivity with its trace prefactor applied exactly once.
- `QuantumTheory.Models.RashbaExchange.finiteCutoffBastinConductivityTensor_hallComponent_eq` — Identifies the antisymmetric projection of the physical tensor with the single normalized finite-cutoff Bastin response.
- `QuantumTheory.Models.RashbaExchange.finiteCutoffBastinHallResponseComponent_rashba_zero` — Normalizes the finite-cutoff full Bastin Hall projection to zero at zero Rashba coupling.
- `QuantumTheory.Models.RashbaExchange.finiteCutoffBastinResponseComponent_rashba_zero_swap` — Establishes exchange symmetry of the ordered finite-cutoff Bastin integral with no Rashba coupling, before Hall projection.
- `QuantumTheory.Models.RashbaExchange.finiteCutoffSurfaceHallResponseComponent_swap` — Exchanging measured and source directions reverses the finite-disk conventional surface projection without rotational assumptions.
- `QuantumTheory.SpinHalf.exchange_apply` — The configuration-level action of spin exchange determines the pullback convention on amplitudes.
- `QuantumTheory.SpinHalf.exchange_involutive` — Exchanging the same pair of sites twice acts identically on arbitrary superpositions.
- `QuantumTheory.SpinHalf.exchange_oneMagnonKet` — On the exact one-magnon basis, site exchange permutes the reversed site without a boson approximation.
- `QuantumTheory.SpinHalf.exchange_polarized` — The fully polarized reference is invariant under every site exchange.
- `QuantumTheory.SpinHalf.id_sub_exchange_isPositive` — Positivity of the exchange deficit supplies the local energy bound independently of the Hamiltonian couplings.
- `QuantumTheory.SpinHalf.norm_polarized` — The polarized product state has unit norm for every finite site set, including the empty set.
- `QuantumTheory.SpinHalf.oneDown_injective` — Distinct reversed sites give distinct configurations without requiring the site set to be finite.
- `QuantumTheory.SpinHalf.spinDot_eq_exchange` — The exchange identity fixes the dimensionful Cartesian spin product for distinct sites and arbitrary Planck scale.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.exactSelfEnergyOfRegulator_isSelfEnergy` — Supplies the two-sided Dyson witness for the exact ensemble average without assuming a Born or self-consistent approximation.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.im_inner_self_averagedGreenOfRegulator_apply` — Relates the averaged Green quadratic form to configuration norm squares, with the half-plane sign fixed by the signed regulator.
- `QuantumTheory.Transport.FiniteDisorderEnsemble.isSelfEnergy_iff_eq_exactSelfEnergyOfRegulator` — Characterizes the unique exact self-energy by the two-sided Dyson relation in arbitrary Hilbert-space dimension.
- `QuantumTheory.cartesianAngularMomentum_eq_rotationGenerator` — Identifies the dimensionful Cartesian generator with the entrywise derivative of the finite rotation at zero.
- `QuantumTheory.cartesianOrbitalFunction_pullback` — Transports a linear orbital coefficient by the transpose of an arbitrary finite-dimensional matrix under radial invariance.
- `QuantumTheory.cartesianRotationGenerator_commutator` — Fixes the cyclic Cartesian bracket orientation over arbitrary commutative rings.
- `QuantumTheory.cartesianRotation_transpose` — Relates the transpose of the finite vector rotation to the opposite angle, independently of a wavefunction model.
- `QuantumTheory.crossProduct_matrix_commutator` — Expresses the Lie action of two arbitrary axes by their cross product over a commutative ring.
- `QuantumTheory.crossProduct_matrix_cube` — Derives the cubic generator identity from unit-axis normalization without assuming a coordinate axis.
- `QuantumTheory.crossProduct_matrix_transpose` — Establishes skewness for any cross-product generator without a unit-axis hypothesis.
- `QuantumTheory.planarOrbitalMatrix_eq_rotationGenerator` — Identifies the planar orbital block as a full-angle Cartesian generator rather than a half-angle spinor action.
- `RadialODE.energy_tendsto_zero_of_firstOrderSystem` — Radial energy decay follows from the two-component differential system without Bessel asymptotics.
- `SecondQuantization.Bosonic.FreeThermalField.grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum` — Fixes the head-first bosonic KMS multiplier q/(q − 1) under the positive energy-gap and trace convergence hypotheses.
- `SecondQuantization.Bosonic.FreeThermalField.grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum` — Resolves a convergent bosonic CCR peel expectation into its position-indexed contractions independently of KMS positivity.
- `SecondQuantization.Bosonic.diagonalCoeff_evolve_annihilate_comp_create` — The diagonal two-field coefficient isolates the bosonic occupation enhancement and the off-mode zero before thermal averaging.
- `SecondQuantization.Bosonic.freeEigenvalue_add` — Finitely supported occupational addition gives additive bosonic energy without a sign assumption on the dispersion.
- `SecondQuantization.Bosonic.freeEigenvalue_removeOccupation_of_pos` — Removing one occupied boson subtracts its mode energy, with nonzero occupation excluding truncated subtraction at the vacuum.
- `SecondQuantization.Bosonic.freeEigenvalue_singleOccupation` — A single occupation recovers its one-particle mode energy for arbitrary dispersion.
- `SecondQuantization.Bosonic.imaginaryTimeEvolveFree_basisState` — The free algebraic evolution acts diagonally on occupation states without an operator exponential or completion.
- `SecondQuantization.Bosonic.imaginaryTimeEvolveFree_comp_annihilate` — Transporting an annihilator through free evolution contributes the negative energy exponent before any trace is taken.
- `SecondQuantization.Bosonic.imaginaryTimeEvolveFree_comp_create` — Transporting a creator through free evolution contributes the positive energy exponent independently of thermal summability.
- `SecondQuantization.Bosonic.imaginaryTimeEvolve_create` — Conjugation of the creation operator gives the positive imaginary-time energy exponent on algebraic Fock space.
- `SecondQuantization.Bosonic.matrixCoeff_create` — The occupation-basis selection rule fixes the creation amplitude at the raised configuration and forces every other matrix coefficient to vanish.
- `SecondQuantization.Common.allExternalVerticesConnected_iff_externalComponentPartition_eq_top` — Characterizes external connectivity by the top partition without excluding vacuum components.
- `SecondQuantization.Common.allExternalVerticesConnected_iff_externalComponentPartition_parts_card_eq_one` — Exposes the single-block cardinality test for connected external cumulants.
- `SecondQuantization.Common.componentMeetsExternal_iff_exists_eq_componentBlock` — Relates components meeting the external sector to blocks generated by external vertices.
- `SecondQuantization.Common.diagonalEvolution_comp_neg` — Canonical cancellation rule for positive then negative imaginary time in the diagonal evolution automorphism.
- `SecondQuantization.Common.diagonalEvolution_neg_comp` — Canonical cancellation rule for negative then positive imaginary time in the diagonal evolution automorphism.
- `SecondQuantization.Common.externalComponentPartition_congr_of_external_fixed` — Shows invariance of the external partition under graph isomorphisms fixing external vertices.
- `SecondQuantization.Common.externallySupportedComponentParts_disjoint_vacuumComponentParts` — Separates externally supported and vacuum components for diagram decomposition.
- `SecondQuantization.Common.finiteGibbsExpectation_four_point` — The normalized four-point contraction formula needs exchange relations only for the leading field and allows any complex exchange factor squaring to one.
- `SecondQuantization.Common.finiteGibbsExpectation_peel_indexed` — The indexed Gibbs peel applies to arbitrary tail lengths without assuming exchange relations among the tail operators or a statistics-specific sign.
- `SecondQuantization.Common.hasNoVacuumComponent_of_preconnected` — Derives vacuum-freeness from preconnectedness with a nonempty external sector.
- `SecondQuantization.Common.heisenbergEvolve_diagonalOperator` — Every basis-diagonal observable is fixed by imaginary-time conjugation independently of energy degeneracies.
- `SecondQuantization.Common.heisenbergEvolve_eq_comp` — Explicit composition formula fixes the left and right signs of imaginary-time conjugation.
- `SecondQuantization.Common.heisenbergEvolve_prod_ofFn_eq_smul` — The energy shifts in an ordered product add without requiring operator commutativity.
- `SecondQuantization.Common.mem_vacuumComponentParts` — Canonical simp rule for membership in the vacuum component family.
- `SecondQuantization.Common.pairing_isSplit_of_externalComponent` — Derives a pairing split from external component support without a valence restriction.
- `SecondQuantization.Common.sequenceInteractionPicture_eq_smul` — Separates label-dependent time factors from an ordered product at distinct insertion times.
- `SecondQuantization.Common.support_interactionPicture_basisState_subset` — Diagonal interaction-picture evolution preserves the finite output support bound for each basis column.
- `SecondQuantization.Fermionic.completedAnnihilate_apply` — Canonical coordinate rule for bounded annihilation on arbitrary completed Fock vectors: occupied outputs vanish and empty outputs read the signed toggled input.
- `SimpleGraph.componentBlock_eq_iff_reachable` — Equates equality of finite component blocks with reachability, allowing rewriting in either direction.
- `SimpleGraph.componentPartitionOn_eq_of_reachable_iff_same_part` — Characterizes the ambient partition of a subtype graph by equality of the prescribed part indices.
- `SimpleGraph.connected_induce_componentBlock` — Establishes connectivity of the graph induced on a finite component block, not just ambient reachability.
- `SimpleGraph.mem_componentBlock_iff_of_reachable` — Transports membership in an arbitrary rooted block along a reachable pair without assuming a distinguished root.
- `SimpleGraph.reachable_finTwo_of_even_left_components` — Even incidence at each component forces the two distinguished vertices into one connected component.
- `SimpleGraph.reachable_iff_same_fiber` — Identifies reachability with equality of dependent fiber indices under edge preservation and within-fiber reachability.
- `SimpleGraph.reachable_sup_edge_of_reachable` — Adding an edge inside a component preserves reachability even for infinite graphs.
- `SphericalMoments.sphericalAverage_coordinate_four` — Identifies the normalized continuous fourth moment of any Cartesian axis as r⁴/5, independently of finite cubature.
- `SphericalMoments.sphericalAverage_coordinate_sq_mul_coordinate_sq` — Separates the distinct-axis mixed moment r⁴/15 from the diagonal fourth moment under the normalized spherical chart.
- `intervalIntegral.MeasurableLocallyBounded.add` — Pointwise addition preserves measurable local boundedness without any continuity assumption on either summand.
- `intervalIntegral.MeasurableLocallyBounded.finCons` — Fixing any outer time preserves cube bounds for the remaining coordinates even when the fixed time lies outside the smaller cube.
- `intervalIntegral.MeasurableLocallyBounded.finsetProd` — Finite products of chamberwise integrands remain measurably locally bounded, including the empty product.
- `intervalIntegral.MeasurableLocallyBounded.finsetSum` — Finite sums preserve measurable local boundedness before integration, including discontinuous branches.
- `intervalIntegral.finiteSignatureBase_signature_eq` — The selected representative of an inhabited signature fiber realizes the original signature, independently of the fallback on empty fibers.

## Other retained API contracts (outside theorem audit)

These structural interfaces are worth retaining, but they are not independent proof declarations
for theorem-audit suppression. Lean compiles proof-valued structure-field projections as
`kind = theorem`; `TheoremCatalog.lean` deliberately excludes those projections from its theorem
audit. The definition listed here also lies outside that audit.

- **`QuantumTheory.Transport.FiniteDisorderEnsemble.probability_sum`** — structure-field normalization of the finite disorder ensemble: all configuration probability weights sum to one.
- **`Combinatorics.SlotShuffle.sdiffLeftSlotsOrderEquiv`** — public finite-set order equivalence used by two independent diagram-standardization modules.
- **`Combinatorics.Pairing.eraseZeroPairEmbedding`** — canonical embedding of the smaller pairing's ordered pair positions into the ambient pairing; unlike a caller-specific cast it preserves the pair index abstraction.
- **`Combinatorics.Pairing.eraseZeroOrderIso`** — canonical strictly increasing equivalence between surviving positions and the smaller finite index type after removing zero and its partner.
- **`Combinatorics.Pairing.eraseZeroPair`** — canonical pairing obtained from restricting a fixed-point-free involution away from position zero and its partner, the recursive datum of the first-pair decomposition.
- **`Combinatorics.Pairing.insertFirstPair`** — canonical inverse construction to deleting the distinguished first pair, reconstituting a larger pairing from a smaller pairing and a chosen nonzero partner.
- **`Combinatorics.Pairing.equivSigma`** — bijective recursion identifying a pairing on 2(n+1) positions with the partner of zero and a pairing on 2n positions; underlies pairing-sum decompositions.
- **`Combinatorics.Pairing.interveningPositionCount`** — geometric count of ambient positions strictly between zero and its partner, the invariant appearing in the crossing-parity recursion.
- **`Finpartition.coarseningsOrderIsoBlockPartitions`** — canonical upper-interval order isomorphism, used for Stirling enumeration and transport of incidence-algebra Möbius functions.
- **`Finpartition.refinementsOrderIsoFiberPartitions`** — canonical lower-interval order isomorphism, used for block-factorized moment sums and multiplicative Möbius coefficients.
