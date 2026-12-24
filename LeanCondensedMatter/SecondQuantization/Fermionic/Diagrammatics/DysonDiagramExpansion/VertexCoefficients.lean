import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.OrderedFields
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.MixedTimePairing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction

set_option linter.style.header false

/-!
# Interaction-picture Dyson coefficients with external fields

Number-conserving vertices expand into their ordered `2 * r` legs. Their stable mixed-time product
carries the fermionic permutation sign of the atomic positions, independent of the Dyson sign.
Equal times retain the stable slot order rather than a symmetrized prescription. At each
finite order the Gibbs expectation of this word produces the Wick pairing sum.

The Gibbs weight uses `H − μN`, while physical-time fields evolve under `H`.
Transport to the shifted dispersion changes only the external-field scalar for number-conserving
vertices. These are formal series, before division by the vacuum series.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

section VertexProduct

variable {Mode : Type*} [LinearOrder Mode]

/-- Independent interaction-vertex label sums reconstruct the full signed
interaction-picture product for any fixed external operators. -/
theorem stableEventOrder_prod_sum_eq_interaction {m n r : ℕ} [Fintype Mode]
    (ε : Mode → ℝ) (times : Fin m → ℝ)
    (ext : Fin m → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (σ : Fin n → ℝ) :
    (-1 : ℂ) ^ n •
      (∑ q : Fin n → Common.NumberConservingVertexLabel Mode r,
        (∏ i, g (q i)) •
          ((Combinatorics.stableEventOrder times σ).map
            (Sum.elim ext (fun i => Common.interactionPicture (fermionEnergy ε)
              (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q i))
              (σ i)))).prod) =
      ((Combinatorics.stableEventOrder times σ).map
        (Sum.elim ext
          (fun i => -Common.interactionPicture (fermionEnergy ε)
            (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
            (σ i)))).prod := by
  classical
  let vertex (i : Fin n) (q : Common.NumberConservingVertexLabel Mode r) :=
    Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg q) (σ i)
  have hfull (i : Fin n) :
      -Common.interactionPicture (fermionEnergy ε)
          (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
          (σ i) = ∑ q : Common.NumberConservingVertexLabel Mode r, (-g q) • vertex i q := by
    change -(Common.heisenbergEvolve (fermionEnergy ε) (σ i)
      (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)) = _
    simp only [Common.fieldInteractionOn, map_sum, map_smul, vertex, neg_smul,
      ← Finset.sum_neg_distrib, Common.interactionPicture]
  have hweight (q : Fin n → Common.NumberConservingVertexLabel Mode r) :
      (∏ i, -g (q i)) = (-1 : ℂ) ^ n * ∏ i, g (q i) := by
    calc
      _ = ∏ i : Fin n, (-1 : ℂ) * g (q i) := by simp only [neg_one_mul]
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  simp only [hfull]
  have hexp := Common.stableEventOrder_prod_sum
    (R := ℂ) (A := Module.End ℂ (OccupationFock Mode)) (m := m) (n := n)
    times σ ext vertex (fun q => -g q)
  simpa only [hweight, Finset.smul_sum, smul_smul, vertex] using hexp.symm

/-- **Vertex-to-atomic operator identity.** The mixed time-ordered product
of full interaction-picture vertices and external fields is exactly the
fermionic atomic-order sign times the product of its mixed-time atomic fields. -/
theorem sourceVertexProduct_eq_atomicProduct {r E n : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    sourceVertexProduct ε externalLabel externalTime q σ =
      sourceOrderSign externalTime •
        (List.ofFn (fun p : Fin (2 * (r * n + E)) =>
          timedFieldOperator ε
            (timeOrderedFields
              externalLabel externalTime q σ p))).prod := by
  let f : Fin (2 * E) ⊕ (Fin n × Fin (2 * r)) → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
    fun leg => timedFieldOperator ε (timedLegField externalLabel externalTime q σ leg)
  have hprod (event : Fin (2 * E) ⊕ Fin n) :
      ((eventLegs (r := r) event).map f).prod =
        vertexEventOperator ε externalLabel externalTime q σ event := by
    cases event with
    | inl e =>
      change externalFieldOperator ε (externalTime e) (externalLabel e) * 1 = _
      exact mul_one _
    | inr v =>
      unfold eventLegs
      rw [List.map_ofFn]
      change (List.ofFn (fun l : Fin (2 * r) => Common.heisenbergEvolve (fermionEnergy ε) (σ v)
        ((Common.NumberConservingVertexLabel.localLeg (q v) l).ladderOperator create annihilate))).prod =
        Common.heisenbergEvolve (fermionEnergy ε) (σ v)
          (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v))
      simp only [Common.fieldVertexOperator, Common.orderedOperatorProduct,
        map_list_prod, List.map_ofFn, Function.comp_def]
  change _ = sourceOrderSign externalTime •
    (List.ofFn (f ∘ timeOrderedLegEquiv (r := r) externalTime σ)).prod
  rw [← List.map_ofFn, ofFn_timeOrderedLegEquiv, List.map_flatMap]
  unfold sourceVertexProduct
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def, hprod]

end VertexProduct

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-! ## Fixed-time Wick expansion -/

/-- Stable ordering of two event families with arbitrary leg counts. Only the total
number of legs must be even. The operator product is already in event order. -/
theorem finiteGibbsExpectation_mixedEventSequence_eq_sum_pairingOn
    {k n m : ℕ} (size : (Fin k ⊕ Fin n) → ℕ)
    (legs : ∀ e, Fin (size e) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (leftTime : Fin k → ℝ) (σ : Fin n → ℝ)
    (h : (∑ e, size e) = 2 * m) :
    let order := Combinatorics.stableEventEquiv leftTime σ
    let t := Sum.elim leftTime σ ∘ order
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate legs) order t) =
      ∑ p : PairingOn (Lex (Σ i : Fin (k + n), Fin (size (order i)))),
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
private noncomputable def fixedWickDiagramEquivMixedData
    {r E n : ℕ} (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    FixedWickDiagram Mode r E n externalLabel ≃
      (Fin n → NumberConservingVertexLabel Mode r) × Pairing (r * n + E) := by
  let coords : WickDiagram Mode r E n ≃ _ :=
    VertexDiagram.EvenBlocks.equivData.trans (Equiv.prodAssoc _ _ _)
  -- Restrict the canonical data equivalence to the specified external labels.
  exact (coords.subtypeEquivOfSubtype (p := fun x => x.1 = externalLabel)).trans <|
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = externalLabel)).trans <|
    (Equiv.uniqueProd _ {a // a = externalLabel}).trans <|
      Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i))
          (Equiv.refl (NumberConservingVertexLabel Mode r)))
        (PairingOn.transportEquiv (ambientLegPositionEquiv (r := r) externalTime σ))

/-- The fixed-external Wick-diagram sum is the vertex-weighted zero-μ finite Gibbs
expectation of the mixed-time atomic operator product, with the fermionic
permutation sign restoring the canonical external/interaction leg order. -/
theorem sum_fixedWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation
    {r E n : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (∑ d : FixedWickDiagram Mode r E n externalLabel,
      d.1.fixedTimeAmplitude ε β g externalTime σ) =
      sourceOrderSign externalTime *
        ∑ q : Fin n → NumberConservingVertexLabel Mode r,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy ε) β
              (List.prod (List.ofFn (fun p : Fin (2 * (r * n + E)) =>
                timedFieldOperator ε
                  (timeOrderedFields
                    externalLabel externalTime q σ p)))) := by
  classical
  let sign := sourceOrderSign externalTime
  let F : ((Fin n → NumberConservingVertexLabel Mode r) × Pairing (r * n + E)) → ℂ :=
    fun x => sign * (∏ i : Fin n, g (x.1 i)) *
      x.2.evaluation (x.2.weight Common.Statistics.fermion)
        (timeOrderedPairValue ε β
          externalLabel externalTime x.1 σ)
  refine (Fintype.sum_equiv
    (fixedWickDiagramEquivMixedData (r := r) externalLabel externalTime σ)
    _ F ?_).trans ?_
  · intro d
    have hweight : d.1.vertexWeight g = ∏ i : Fin n, g (d.1.vertexLabelSequence i) :=
      (Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
        (fun v => g (d.1.vertexLabel v))).symm
    simp only [WickDiagram.fixedTimeAmplitude,
      WickDiagram.mixedPairingValue, hweight, d.2]
    rfl
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hwick := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn
    ε β 0 (OrderIso.refl (Fin (2 * (r * n + E))))
    (timeOrderedFields externalLabel externalTime q σ)
  simp only [sub_zero] at hwick
  dsimp only [F]
  rw [← mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun z : ℂ => sign * (∏ i, g (q i)) * z) hwick.symm

/-! ## Integrated physical coefficients -/

/-- Order-n Dyson integrand of full interaction-picture number-conserving
vertices inserted among a fixed family of external fermionic fields.

The Gibbs state is the normalized grand-canonical finite Gibbs expectation
with explicit μ; physical imaginary-time evolution remains at ε. The Dyson (-1)^n
factor is distinct from the fermionic mixed-time ordering sign. -/
noncomputable def sourceVertexDysonIntegrand {r E n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  (-1 : ℂ) ^ n *
    ∑ q : Fin n → NumberConservingVertexLabel Mode r,
      (∏ i : Fin n, g (q i)) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (sourceVertexProduct ε externalLabel externalTime q σ)

/-- Integrate the source vertex integrand over the ordered simplex. -/
noncomputable def sourceVertexDysonCoefficient {r E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (sourceVertexDysonIntegrand ε β μ g externalLabel externalTime)

/-- Physical-H Dyson coefficients at explicit μ are transported to the effective
dispersion with a scalar independent of the integration coordinates and order. -/
theorem sourceVertexDysonCoefficient_eq_shiftedDispersion {r E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    sourceVertexDysonCoefficient ε β μ g externalLabel externalTime n =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime *
        sourceVertexDysonCoefficient
          (fun k => ε k - μ) β 0 g externalLabel externalTime n := by
  unfold sourceVertexDysonCoefficient sourceVertexDysonIntegrand
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  simp only [sourceVertexProduct_eq_shiftedDispersion ε μ,
    map_smul, smul_eq_mul, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ac_rfl

/-- Pointwise Wick expansion of the physical vertex integrand, including the
chemical-potential factor on the external fields. -/
private theorem sourceVertexDysonIntegrand_eq_sum
    {r E n : ℕ} (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    sourceVertexDysonIntegrand ε β μ g externalLabel externalTime σ =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime *
        ∑ d : FixedWickDiagram Mode r E n externalLabel,
          d.1.dysonFixedTimeAmplitude (fun k => ε k - μ) β g externalTime σ := by
  classical
  unfold sourceVertexDysonIntegrand
  let δ : Mode → ℝ := fun k => ε k - μ
  let c := externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime
  change _ = c * ∑ d : FixedWickDiagram Mode r E n externalLabel,
    d.1.dysonFixedTimeAmplitude δ β g externalTime σ
  simp only [WickDiagram.dysonFixedTimeAmplitude_eq_sign_mul, ← Finset.mul_sum,
    sum_fixedWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation]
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

/-- Fixed-order, fixed-time Wick expansion for a stable product of whole
time-local even source words and number-conserving interaction vertices. Only
interaction vertices carry couplings and the Dyson sign. The external chemical
potential factor need not be one for a general even word. The slots supplied
here are the consecutively indexed fields of the chosen source words. -/
theorem evenBlockDysonIntegrand_eq_sum_fixedTimeAmplitude
    {r E k n : ℕ} (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode)
    (owner : Fin (2 * E) → Fin k) (hmono : Monotone owner)
    (heven : ∀ v, 2 ∣ Fintype.card {i // owner i = v})
    (time : Fin k → ℝ) (σ : Fin n → ℝ) :
    (-1 : ℂ) ^ n * ∑ q : Fin n → NumberConservingVertexLabel Mode r,
        (∏ i, g (q i)) * finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (((stableEventOrder time σ).map fun e =>
            ((sourceEventBlock owner e).map
              (vertexEventOperator ε labels (time ∘ owner) q σ)).prod).prod) =
      externalFieldFamilyChemicalPotentialFactor μ labels (time ∘ owner) *
        ∑ d : FixedWickDiagram Mode r E n labels,
          d.1.dysonFixedTimeAmplitude (fun i => ε i - μ) β g (time ∘ owner) σ := by
  simpa only [sourceVertexDysonIntegrand,
    sourceVertexProduct_eq_evenBlockProduct ε labels owner hmono heven] using
    sourceVertexDysonIntegrand_eq_sum ε β μ g labels (time ∘ owner) σ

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
    {r E n : ℕ} (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.MeasurableLocallyBounded
      (sourceVertexDysonIntegrand (n := n) ε β μ g externalLabel externalTime) := by
  classical
  rw [funext (sourceVertexDysonIntegrand_eq_sum ε β μ g externalLabel externalTime)]
  exact (intervalIntegral.measurableLocallyBounded_const _).mul
    (intervalIntegral.MeasurableLocallyBounded.finsetSum Finset.univ _
      (fun d _ => d.1.measurableLocallyBounded_dysonFixedTimeAmplitude _ β g externalTime))

/-- At μ = 0, the interaction-picture vertex Dyson coefficient equals the
integrated Wick-diagram coefficient at each finite perturbative order. -/
theorem sourceVertexDysonCoefficient_eq_sourceDysonCoefficient
    {r E : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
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
      (fun d : FixedWickDiagram Mode r E n externalLabel =>
        d.1.dysonFixedTimeAmplitude ε β g externalTime)
      (fun d _ => d.1.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime))
  intro σ
  simpa only [externalFieldFamilyChemicalPotentialFactor_zero, sub_zero, one_mul] using
    sourceVertexDysonIntegrand_eq_sum ε β 0 g externalLabel externalTime σ

/-- Formal series of explicit-μ free-Gibbs interaction-picture vertex Dyson coefficients. -/
noncomputable def sourceVertexDysonSeries {r E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (sourceVertexDysonCoefficient
    ε β μ g externalLabel externalTime)

/-- The explicit-μ physical-H series equals the Wick-diagram series at shifted
dispersion, with the external-field chemical-potential scalar. -/
theorem sourceVertexDysonSeries_eq_shiftedSourceDysonSeries {r E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceVertexDysonSeries ε β μ g externalLabel externalTime =
      PowerSeries.C (externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime) *
        sourceDysonSeries (fun k => ε k - μ) β g externalLabel externalTime := by
  ext n
  simp only [PowerSeries.coeff_C_mul, sourceVertexDysonSeries, sourceDysonSeries,
    PowerSeries.coeff_mk]
  rw [sourceVertexDysonCoefficient_eq_shiftedDispersion,
    sourceVertexDysonCoefficient_eq_sourceDysonCoefficient]

end Fermionic
end SecondQuantization
