# Retained theorem audit declarations

The theorem catalog exposes structural review signals such as low compiled-consumer count,
direct-wrapper status, and terminal status. None of these signals is automatic evidence that a
public theorem should be removed. A declaration remains public when it is the canonical statement
of an independently useful mathematical or physical fact, a deliberate simplification boundary, or
a stable domain-level API.

The theorem entries in the list below have been semantically reviewed and are intentionally retained
when structural audit signals might otherwise suggest removing them. Other structural API contracts are
listed separately at the end of this document and are not retained theorem exceptions.

Only the leading declaration name of a bullet under **Retained declarations** sets
`retainedMention`; the completed table uses only its **Lean declaration(s)** column.
Prefer exact names (including root declarations). A legacy basename qualifies only if
it identifies a single source declaration in the audit. Missing or ambiguous names
are listed with candidates in the generated report and do not suppress any queue. Retained declarations keep their structural attributes in the full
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
- `SecondQuantization.Fermionic.toggleOccupationEquiv_symm` — canonical `@[simp]` involution law for the occupation-toggle equivalence, providing a public normalization rule for reversed toggles.

- `QuantumMechanics.SingleParticle.Continuum.ContinuumSchrodingerEvolution1D.totalProbability1D_l2_propagator` — conservation of Born probability directly on the physical Hilbert space, without a Schwartz representative assumption.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.orbitalDipoleDerivative_eq` — with the position projector on site zero, the two-site orbital dipole derivative equals the onsite crystal-field torque minus the outgoing conventional orbital current.
- `QuantumTheory.Models.OrbitalTransport.TwoSite.orbitalChargeForceResponse_eq_neg_reverse` — the two-site Gibbs model gives the signed orbital/charge force-response exchange with actual coordinate-conjugation time reversal; not a transverse Hall or nonzero-coefficient claim.
- `QuantumTheory.LinearResponse.KuboTimeReversalData.displacementForceResponse_reverse` — signed fixed-positive-rate reciprocity of intensive current responses to conjugate displacement forces, including the derived contact without a separate covariance assumption.
- `QuantumTheory.LinearResponse.KuboTimeReversalData.conductivityFamily_reverse_iff` — exact criterion for signed exchange of finite-time coefficients: matching contact means or vanishing normalization.
- `QuantumTheory.LinearResponse.KuboTimeReversalData.conductivityFamily_isOnsagerReciprocal_iff` — finite-time unsigned Onsager reciprocity iff every nonzero coefficient connects equal parities, given stationary density and signed covariance of the contact means.
- `SecondQuantization.Bosonic.grandCanonicalGibbsExpectation_eq_sum_pairing_concrete` — explicit-chemical-potential free-boson Wick/Bloch–de Dominicis factorization for the named grand-canonical Gibbs expectation; retain the physically meaningful pairing endpoint.
- `SecondQuantization.Common.grandCanonicalPartitionFunction_pos` — grand-canonical partition-function positivity for an occupation basis with a vacuum; this is the normalization boundary for full-Fock Gibbs states and sector probabilities.

- `Dyson.hasSum_intervalIntegral_integrand_of_bound` — generic dominated-convergence result exchanging an interacting Dyson/Volterra series with the Bochner interval integral under explicit continuous bounded-interaction hypotheses; this is an independent analytic endpoint, not a disposable one-consumer proof wrapper.
- `Dyson.majorant_norm_mul_le_pow_mul_majorant` — independent unit-coupling-ball termwise factorial-majorant inequality factoring out an arbitrary power of coupling; retain the reusable estimate rather than inlining its nontrivial proof into the only current evolution-remainder consumer.
- `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_timeReversed` — Pointwise sign reversal at opposite momenta for an antiunitary partner, without a symmetry assumption on the original system.
- `QuantumTheory.Transport.Topology.PeriodicBlochProjector.chernIntegral_timeReversed` — Opposite projector Chern integrals on any reciprocal fundamental domain; momentum inversion may change the domain, and no integrality is claimed.
- `QuantumTheory.Transport.Topology.PeriodicBlochProjector.berryCurvature_eq_pointwiseBerryCurvature_of_rankOne` — Local rank-one projector/eigenvector Berry-curvature identification under explicit projector and derivative equalities, without assuming a global eigenvector gauge.
- `QuantumTheory.Models.MassiveDirac.berryCurvature_neg_mass` — Reversal of the massive-Dirac algebraic Berry curvature under reversal of the time-reversal-breaking mass; this is a model symmetry, not curvature geometry at a degeneracy.
- `QuantumTheory.Models.MassiveDirac.pointwiseBerryCurvature_xy_eq_berryCurvature` — Nondegenerate-band identification of the physical x-y eigenbasis Berry curvature with the closed massive-Dirac formula; retain the geometric model endpoint.
- `QuantumTheory.Models.RashbaExchange.forceMatrixBerryCurvature_eq_berryCurvature` — Nondegenerate Rashba-exchange interband force-matrix curvature equals the closed model Berry curvature, with nonzero spin-orbit splitting explicitly required.
- `QuantumTheory.Models.Parabolic2DEG.finiteCutoffConductivityTensor_hallComponent_eq_zero` — Scalar current exchange eliminates the Hall projection at finite cutoff, independently of angular cancellation.
- `QuantumTheory.Transport.lifetimeOfDamping_mul_lorentzianNumerator` — Scalar Kubo trace normalization for nonzero width: the pole lifetime times η/π gives ℏ/(2π). It does not identify a regulator with physical damping or determine a transport time.
- `QuantumTheory.Models.MassiveDirac.berryCurvature_massless` — Massless limit of the model's algebraic Berry-curvature formula is zero; a useful band-symmetry benchmark, not a claim that the degeneracy itself has a regular eigenvector gauge.
- `QuantumTheory.Models.MassiveDirac.tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop` — The occupation-derived finite-cutoff Berry weight tends to the metallic continuum value as the UV cutoff increases under |m| ≤ εF; this is a physical weight limit, not an unrestricted lattice/Chern theorem.
- `QuantumTheory.Transport.hbar_mul_fullAngleMomentumMeasurePrefactor` — One factor of ℏ times the full-angle momentum measure gives 1/(2πℏ), independently of any Hall or Berry convention; the Lean identity uses totalized real-field division.
- `QuantumTheory.Models.MassiveDirac.tendsto_intrinsicHallConductivityCutoff_atTop` — The occupation-derived clean intrinsic Hall conductivity converges as the positive-energy cutoff is removed under |m| ≤ εF, including the massless endpoint; do not infer a disorder or thermodynamic limit.
- `QuantumTheory.Models.MassiveDirac.cleanBandFockHallDensity_eq_neg_chargeSq_berryCurvature` — Gauge-free identification of a clean occupied-band full-Fock Hall current block with minus charge squared times massive-Dirac Berry curvature; retains the Kubo-to-geometric physical meaning.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseDiagonalFockHallResponse_re` — Positive-broadening pointwise Hall response of an arbitrary normalized diagonal two-mode Fock state tends to its band-occupation-weighted clean limit; the weights are many-body occupation marginals.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseGrandCanonicalFockHallResponse_re` — Grand-canonical pointwise full-Fock Hall response tends to the Fermi–Dirac-weighted clean band result with explicit β and μ under positive ℏ and a nonzero band gap; not an infinite-volume Gibbs theorem.
- `QuantumTheory.Models.MassiveDirac.tendsto_pointwiseFockHallResponse_re` — Positiv