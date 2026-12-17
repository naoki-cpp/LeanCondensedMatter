import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.VacuumCancellation

set_option linter.style.header false

/-!
# Interaction-picture Dyson coefficients with external fields

Full quartic vertices expand into their four ordered legs. Their stable mixed-time product
carries the fermionic permutation sign of the atomic positions, independent of the Dyson sign.
Equal times retain the stable slot order rather than a symmetrized prescription. At each
finite order the Gibbs expectation of this word produces the Wick pairing sum.

The Gibbs weight uses `H − μN`, while physical-time fields evolve under `H`.
Transport to the shifted dispersion changes only the external-field scalar for neutral quartic
vertices. Vacuum cancellation gives the formal normalized series, not analytic convergence or
connectedness between all external fields.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

section VertexProduct

variable {Mode : Type*} [LinearOrder Mode]

/-- **Vertex-to-atomic operator identity.** The mixed time-ordered product
of full interaction-picture vertices and external fields is exactly the
fermionic atomic-order sign times the product of its mixed-time atomic fields. -/
theorem sourceVertexProduct_eq_atomicProduct {E n : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    sourceVertexProduct ε externalLabel externalTime q σ =
      sourceOrderSign externalTime σ •
        (List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
          timedFieldOperator ε
            (timeOrderedFields
              externalLabel externalTime q σ p))).prod := by
  let f : Fin (2 * E) ⊕ (Fin n × Fin 4) → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
    fun leg => timedFieldOperator ε (timedLegField externalLabel externalTime q σ leg)
  have hprod (event : Fin (2 * E) ⊕ Fin n) :
      ((eventLegs event).map f).prod =
        vertexEventOperator ε externalLabel externalTime q σ event := by
    cases event with
    | inl e =>
      change externalFieldOperator ε (externalTime e) (externalLabel e) * 1 = _
      exact mul_one _
    | inr v =>
      unfold eventLegs
      rw [List.map_ofFn]
      change (List.ofFn (fun l : Fin 4 => Common.heisenbergEvolve (fermionEnergy ε) (σ v)
        ((Common.quarticLocalLeg (q v) l).ladderOperator create annihilate))).prod =
        Common.heisenbergEvolve (fermionEnergy ε) (σ v)
          (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v))
      simp only [Common.fieldVertexOperator, Common.orderedOperatorProduct,
        map_list_prod, List.map_ofFn, Function.comp_def]
  change _ = sourceOrderSign externalTime σ •
    (List.ofFn (f ∘ timeOrderedLegEquiv externalTime σ)).prod
  have h := congrArg (List.map f) (timeOrderedLegs_eq_ofFn externalTime σ)
  rw [List.map_ofFn] at h
  rw [← h]
  unfold sourceVertexProduct timeOrderedLegs
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def, hprod]

end VertexProduct

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-! ## Fixed-time Wick expansion -/

/-- Fixed-time Wick expansion for a stable mixed sequence of one-legged external
events and arbitrary interaction leg families. The parity witness concerns the
total number of atomic legs, not a uniform interaction width. The global
ordering sign can be supplied by the relative event shuffle. -/
theorem finiteGibbsExpectation_mixedEventSequence_eq_sum_pairingOn
    {E n m : ℕ} (size : (Fin (2 * E) ⊕ Fin n) → ℕ)
    (legs : ∀ e, Fin (size e) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (h : (∑ e, size e) = 2 * m) :
    let order := Combinatorics.stableEventEquiv externalTime σ
    let t := Sum.elim externalTime σ ∘ order
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate legs) order t) =
      ∑ p : PairingOn (Lex (Σ i : Fin (2 * E + n), Fin (size (order i)))),
        p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            ⟨t (ofLex a).1, legs (order (ofLex a).1) (ofLex a).2⟩
            ⟨t (ofLex b).1, legs (order (ofLex b).1) (ofLex b).2⟩) := by
  intro order t
  exact finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn
    legs ε β μ order
    (FiniteIndex.dependentBlockOrderIso (fun i => size (order i))
      ((Equiv.sum_comp order size).trans h)) t

/-- Reindex a fixed-external diagram by its interaction-label sequence and its
pairing in the actual mixed-time atomic field order. -/
private noncomputable def fixedQuarticWickDiagramEquivMixedData
    {E n : ℕ} (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    FixedQuarticWickDiagram Mode E n externalLabel ≃
      (Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E) := by
  let coords : QuarticWickDiagram Mode E n ≃ _ :=
    QuarticDiagram.equivData.trans (Equiv.prodAssoc _ _ _)
  -- Restrict the canonical data equivalence to the specified external labels.
  exact (coords.subtypeEquivOfSubtype (p := fun x => x.1 = externalLabel)).trans <|
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = externalLabel)).trans <|
    (Equiv.uniqueProd _ {a // a = externalLabel}).trans <|
      Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i))
          (Equiv.refl (QuarticVertexLabel Mode)))
        (PairingOn.transportEquiv (ambientLegPositionEquiv externalTime σ))

/-- The fixed-external Wick-diagram sum is the vertex-weighted zero-μ finite Gibbs
expectation of the mixed-time atomic operator product, with the fermionic
permutation sign restoring the canonical external/interaction leg order. -/
theorem sum_fixedQuarticWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation
    {E n : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (∑ d : FixedQuarticWickDiagram Mode E n externalLabel,
      d.1.fixedTimeAmplitude ε β g externalTime σ) =
      sourceOrderSign externalTime σ *
        ∑ q : Fin n → QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy ε) β
              (List.prod (List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
                timedFieldOperator ε
                  (timeOrderedFields
                    externalLabel externalTime q σ p)))) := by
  classical
  let sign := sourceOrderSign externalTime σ
  let F : ((Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E)) → ℂ :=
    fun x => sign * (∏ i : Fin n, g (x.1 i)) *
      x.2.evaluation (x.2.weight Common.Statistics.fermion)
        (timeOrderedPairValue ε β
          externalLabel externalTime x.1 σ)
  refine (Fintype.sum_equiv
    (fixedQuarticWickDiagramEquivMixedData externalLabel externalTime σ)
    _ F ?_).trans ?_
  · intro d
    have hweight : d.1.vertexWeight g = ∏ i : Fin n, g (d.1.vertexLabelSequence i) :=
      (Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
        (fun v => g (d.1.vertexLabel v))).symm
    simp only [QuarticWickDiagram.fixedTimeAmplitude,
      QuarticWickDiagram.mixedPairingValue, hweight, d.2]
    rfl
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hwick := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn
    ε β 0 (OrderIso.refl (Fin (2 * (2 * n + E))))
    (timeOrderedFields externalLabel externalTime q σ)
  simp only [sub_zero] at hwick
  dsimp only [F]
  rw [← mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun z : ℂ => sign * (∏ i, g (q i)) * z) hwick.symm

/-! ## Integrated physical coefficients -/

/-- Order-n Dyson coefficient of full interaction-picture quartic
vertices inserted among a fixed family of external fermionic fields.

The Gibbs state is the normalized grand-canonical finite Gibbs expectation
with explicit μ; physical imaginary-time evolution remains at ε. The Dyson (-1)^n
factor is distinct from the fermionic mixed-time ordering sign. -/
noncomputable def sourceVertexDysonCoefficient {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n *
      ∑ q : Fin n → QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (sourceVertexProduct
              ε externalLabel externalTime q σ))

/-- Physical-H Dyson coefficients at explicit μ are transported to the effective
dispersion with a scalar independent of the integration coordinates and order. -/
theorem sourceVertexDysonCoefficient_eq_shiftedDispersion {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    sourceVertexDysonCoefficient ε β μ g externalLabel externalTime n =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime *
        sourceVertexDysonCoefficient
          (fun k => ε k - μ) β 0 g externalLabel externalTime n := by
  unfold sourceVertexDysonCoefficient
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  simp only [sourceVertexProduct_eq_shiftedDispersion ε μ,
    map_smul, smul_eq_mul, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ac_rfl

/-- Pointwise Wick expansion of the physical vertex integrand, including the
chemical-potential factor on the external fields. -/
private theorem sourceVertexDysonIntegrand_eq_sum
    {E n : ℕ} (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (-1 : ℂ) ^ n *
      (∑ q : Fin n → QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
            (sourceVertexProduct ε externalLabel externalTime q σ)) =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime *
        ∑ d : FixedQuarticWickDiagram Mode E n externalLabel,
          d.1.dysonFixedTimeAmplitude (fun k => ε k - μ) β g externalTime σ := by
  classical
  let δ : Mode → ℝ := fun k => ε k - μ
  let c := externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime
  change _ = c * ∑ d : FixedQuarticWickDiagram Mode E n externalLabel,
    d.1.dysonFixedTimeAmplitude δ β g externalTime σ
  simp only [QuarticWickDiagram.dysonFixedTimeAmplitude_eq_sign_mul, ← Finset.mul_sum,
    sum_fixedQuarticWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation]
  rw [mul_left_comm c ((-1 : ℂ) ^ n)]
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ n * z)
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [sourceVertexProduct_eq_shiftedDispersion ε μ]
  change _ * Common.finiteGibbsExpectation (fermionEnergy δ) β
      (c • sourceVertexProduct δ externalLabel externalTime q σ) = _
  rw [sourceVertexProduct_eq_atomicProduct]
  simp only [map_smul, smul_eq_mul]
  ring

omit [LinearOrder Mode] [Fintype Mode] in
private theorem externalFieldFamilyChemicalPotentialFactor_zero {E : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    externalFieldFamilyChemicalPotentialFactor 0 externalLabel externalTime = 1 :=
  Finset.prod_eq_one (fun i _ => by
    cases externalLabel i <;> simp [externalFieldChemicalPotentialFactor])

/-- The physical vertex Dyson integrand is measurable and locally bounded,
also at nonzero chemical potential. This follows from the existing signed
Wick diagram amplitudes at the shifted dispersion, not from continuity
across time-ordering chambers. -/
theorem measurableLocallyBounded_sourceVertexDysonIntegrand
    {E n : ℕ} (ε : Mode → ℝ) (β μ : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.MeasurableLocallyBounded (fun σ : Fin n → ℝ =>
      (-1 : ℂ) ^ n *
        ∑ q : Fin n → QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
              (sourceVertexProduct ε externalLabel externalTime q σ)) := by
  classical
  rw [funext (sourceVertexDysonIntegrand_eq_sum ε β μ g externalLabel externalTime)]
  exact (intervalIntegral.measurableLocallyBounded_const _).mul
    (intervalIntegral.MeasurableLocallyBounded.finsetSum Finset.univ _
      (fun d _ => d.1.measurableLocallyBounded_dysonFixedTimeAmplitude _ β g externalTime))

/-- At μ = 0, the interaction-picture vertex Dyson coefficient equals the
integrated Wick-diagram coefficient at each finite perturbative order. -/
theorem sourceVertexDysonCoefficient_eq_sourceDysonCoefficient
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    sourceVertexDysonCoefficient
        ε β 0 g externalLabel externalTime n =
      sourceDysonCoefficient
        ε β g externalLabel externalTime n := by
  classical
  refine (intervalIntegral.orderedSimplexIntegral_congr ?_).trans
    (intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
      Finset.univ n β
      (fun d : FixedQuarticWickDiagram Mode E n externalLabel =>
        d.1.dysonFixedTimeAmplitude ε β g externalTime)
      (fun d _ => d.1.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime))
  intro σ
  simpa only [externalFieldFamilyChemicalPotentialFactor_zero, sub_zero, one_mul] using
    sourceVertexDysonIntegrand_eq_sum ε β 0 g externalLabel externalTime σ

/-- Formal series of explicit-μ free-Gibbs interaction-picture vertex Dyson coefficients. -/
noncomputable def sourceVertexDysonSeries {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (sourceVertexDysonCoefficient
    ε β μ g externalLabel externalTime)

/-- Series-level physical-H transport at arbitrary chemical potential. -/
theorem sourceVertexDysonSeries_eq_shiftedDispersion {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceVertexDysonSeries ε β μ g externalLabel externalTime =
      PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime) *
        sourceVertexDysonSeries
          (fun k => ε k - μ) β 0 g externalLabel externalTime := by
  ext n
  simp only [PowerSeries.coeff_C_mul, sourceVertexDysonSeries, PowerSeries.coeff_mk]
  exact sourceVertexDysonCoefficient_eq_shiftedDispersion
    ε β μ g externalLabel externalTime n

/-- At μ = 0, the interaction-picture vertex Dyson formal series is the already-proved
diagrammatic external-insertion series. -/
theorem sourceVertexDysonSeries_eq_sourceDysonSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceVertexDysonSeries ε β 0 g externalLabel externalTime =
      sourceDysonSeries ε β g externalLabel externalTime := by
  ext n
  simp only [sourceVertexDysonSeries, sourceDysonSeries,
    PowerSeries.coeff_mk]
  exact sourceVertexDysonCoefficient_eq_sourceDysonCoefficient
    ε β g externalLabel externalTime n

/-- The physical-H vertex series at arbitrary μ factors into its effective-dispersion
vacuum-free diagram series (with the physical external-field scalar) and normalized
grand-canonical vacuum series. No new Wick or shuffle expansion is required. -/
theorem sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    {E : ℕ} (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceVertexDysonSeries ε β μ g externalLabel externalTime =
      (PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime) *
        vacuumFreeSourceDysonSeries (fun k => ε k - μ) β g
          externalLabel externalTime) *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
            (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) := by
  rw [sourceVertexDysonSeries_eq_shiftedDispersion,
    sourceVertexDysonSeries_eq_sourceDysonSeries,
    sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
      (fun k => ε k - μ) β hβ, mul_assoc]

end Fermionic
end SecondQuantization
