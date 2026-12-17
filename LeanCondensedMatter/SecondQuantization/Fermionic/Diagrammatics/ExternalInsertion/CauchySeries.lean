import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.DysonSeries
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinarySlotShuffle
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFactorization
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Set.PowersetCard
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.SupportFiber
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

set_option linter.style.header false

/-!
# Support fibers and vacuum-free Dyson series

The external labels constrain only the vacuum-free factor. At order `m + k`,
fix the `m` externally supported interactions and the `k` vacuum interactions,
then sum their shuffles to obtain a product of ordered integrals. The bound
`0 ≤ β` is used to integrate the strict-order vacuum identity, not to reindex
the finite sums.

Summing over support cardinalities gives the Cauchy product with the normalized
vacuum partition series. Cancelling that series removes only pure-vacuum
components; several components meeting the external sector remain possible.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- A fixed standardized support fiber is the corresponding binary shuffle
integral, with the vacuum factor evaluated at correctly oriented pair endpoints.
This is the bridge from fixed-support integration to the shuffle sum. -/
private theorem externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
    (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    {E m k : ℕ} (shuffle : SlotShuffle m k)
    (q : {ext : ExternalInsertionDiagram
          (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k)
    (externalTime : Fin (2 * E) → ℝ) :
    let p := (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
      (E := E) shuffle).symm q
    let d := (ExternalInsertionDiagram.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p
    ExternalInsertionWickDiagram.dysonAmplitude d.1 ε β g externalTime =
      intervalIntegral.orderedSimplexIntegral (m + k) β
        (shuffle.integrand
          (fun σ => ExternalInsertionWickDiagram.dysonFixedTimeAmplitude q.1.1 ε β g externalTime σ)
          (fun σ => (ExternalInsertionWickDiagram.ofOrderedVacuum q.2).dysonFixedTimeAmplitude
            ε β g (Fin.elim0 : Fin 0 → ℝ) σ)) := by
  classical
  obtain ⟨p, rfl⟩ := (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
    (ExternalLabel := Common.FieldLabel Mode) (InternalLabel := QuarticVertexLabel Mode)
    (E := E) shuffle).surjective q
  dsimp only
  rw [Equiv.symm_apply_apply, ExternalInsertionWickDiagram.dysonAmplitude]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  simp only [SlotShuffle.integrand, ← shuffle.leftSlots_orderEmbOfFin,
    ← shuffle.sdiffLeftSlots_orderEmbOfFin]
  exact externalInsertionAssembleExternalVacuum_dysonFixedTimeAmplitude_eq_standalone_mul_zeroExternal
    ε β g shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)
    shuffle.card_sdiff_leftSlots p.1.1 p.2 externalTime σ

open Classical in
/-- A fixed-external-label vacuum-free diagram sum is the same as the
unrestricted vacuum-free sum with an exact external-label indicator.
The weight may already impose an independent condition, such as fixing
the physical external-component partition. -/
theorem sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    {E m : ℕ} {M : Type*} [AddCommMonoid M]
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    [Fintype (VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel)]
    (weight : ExternalInsertionWickDiagram Mode E m → M) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel,
      weight d.1.1) =
      ∑ ext : {d : ExternalInsertionWickDiagram Mode E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then weight ext.1 else 0 := by
  classical
  let L (d : ExternalInsertionWickDiagram Mode E m) := d.externalLabel = externalLabel
  let V (d : ExternalInsertionWickDiagram Mode E m) := HasNoVacuumComponent d.vertexGraph
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact Fintype.sum_equiv
    ((Equiv.subtypeSubtypeEquivSubtypeInter L V).trans
      ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter V L).symm)) _ _ (fun _ => rfl)

/-- The ordinary ordered vacuum coefficient is recovered at the integration boundary. -/
private theorem orderedQuarticVacuum_dysonAmplitude_eq_orderedContribution
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : QuarticVertexLabel Mode → ℂ)
    {k : ℕ} (x : VertexDiagram.OrderedData (fun _ : QuarticVertexLabel Mode => Fin 4) k) :
    (ExternalInsertionWickDiagram.ofOrderedVacuum x).dysonAmplitude
        ε β g (Fin.elim0 : Fin 0 → ℝ) =
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x) := by
  unfold ExternalInsertionWickDiagram.dysonAmplitude
  calc
    _ = intervalIntegral.orderedSimplexIntegral k β
        (orderedVacuumDysonIntegrand Common.quarticLocalLeg ε β g x) := by
      apply intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti k β hβ
      intro σ hσ _
      exact ExternalInsertionWickDiagram.ofOrderedVacuum_dysonFixedTimeAmplitude x ε β g σ hσ
    _ = _ := by
      unfold orderedVacuumDysonIntegrand
      exact intervalIntegral.orderedSimplexIntegral_smul k β
        ((-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)))
        (orderedVacuumPairingEvaluation Common.quarticLocalLeg ε β x)

open Classical in
/-- The sum over all fixed-cardinality external-support fibers is one factor
of the Cauchy convolution with the normalized vacuum Dyson series. -/
theorem externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (m k : ℕ) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))),
      ∑ p : {ext : ExternalInsertionDiagram
        (Common.FieldLabel Mode) (QuarticVertexLabel Mode) E (m + k) T //
        HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ T),
        if p.1.1.externalLabel = externalLabel then
          ExternalInsertionWickDiagram.dysonAmplitude
            (((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ T)).symm p).1 :
                ExternalInsertionWickDiagram Mode E (m + k))
            ε β g externalTime
        else 0) =
      vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  classical
  letI : Fintype {T : Finset (Fin (m + k)) // T.card = m} :=
    inferInstanceAs (Fintype (Set.powersetCard (Fin (m + k)) m))
  rw [Finset.sum_subtype
    (p := fun T : Finset (Fin (m + k)) => T.card = m)
    (Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))))
    (fun T => by simp)]
  refine (ExternalInsertionDiagram.sum_leftSlotSet_standardizedSupportFiber
    (m := m) (k := k) (F := fun d : ExternalInsertionWickDiagram Mode E (m + k) =>
      if d.externalLabel = externalLabel then d.dysonAmplitude ε β g externalTime else 0)).trans ?_
  -- Sum shuffles for each fixed pair before separating the two diagram sums.
  unfold vacuumFreeExternalInsertionDysonCoefficient
  rw [Finset.sum_comm, Fintype.sum_prod_type,
    sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
      externalLabel (fun d => d.dysonAmplitude ε β g externalTime),
    ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
      (fun _ => dvd_mul_right 2 2) Common.quarticLocalLeg ε β g k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ext _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let d : ExternalInsertionWickDiagram Mode E m := ext.1
  let v := ExternalInsertionWickDiagram.ofOrderedVacuum x
  calc
    _ = ∑ shuffle : SlotShuffle m k,
          if ext.1.externalLabel = externalLabel then
            intervalIntegral.orderedSimplexIntegral (m + k) β
              (shuffle.integrand (d.dysonFixedTimeAmplitude ε β g externalTime)
                (v.dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ)))
          else 0 :=
      Finset.sum_congr rfl fun shuffle _ => if_congr Iff.rfl
        (externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
          ε β g shuffle (ext, x) externalTime) rfl
    _ = _ := by
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_mul, zero_mul,
        ← orderedQuarticVacuum_dysonAmplitude_eq_orderedContribution ε β hβ g x]
      refine if_congr Iff.rfl ?_ rfl
      exact SlotShuffle.sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
        m k β _ _
        (d.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime)
        (v.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g (Fin.elim0 : Fin 0 → ℝ))

open Classical in
/-- The arbitrary-external Dyson coefficient is the Cauchy convolution of
vacuum-free external-insertion coefficients and normalized vacuum coefficients. -/
theorem externalInsertionDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionDysonCoefficient ε β g externalLabel externalTime n =
      ∑ m ∈ Finset.range (n + 1),
        vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
          PowerSeries.coeff (n - m) (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))) := by
  classical
  have hfixed :
      (∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
        d.1.dysonAmplitude ε β g externalTime) =
        ∑ d : ExternalInsertionWickDiagram Mode E n,
          if d.externalLabel = externalLabel then
            d.dysonAmplitude ε β g externalTime
          else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  unfold externalInsertionDysonCoefficient
  rw [hfixed, ExternalInsertionDiagram.sum_eq_sum_externalSupportFiber]
  have regroup (F : Finset (Fin n) → ℂ) :
      (∑ T : {T : Finset (Fin n) // T ⊆ Finset.univ}, F T.1) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), F T := by
    rw [← Finset.sum_subtype (p := fun T : Finset (Fin n) => T ⊆ Finset.univ)
      ((Finset.univ : Finset (Fin n)).powerset) (fun T => by simp) F,
      Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine (regroup (fun T =>
    ∑ p : {ext : ExternalInsertionDiagram (Common.FieldLabel Mode)
        (QuarticVertexLabel Mode) E n T // HasNoVacuumComponent ext.vertexGraph} ×
        VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4) (Finset.univ \ T),
      if p.1.1.externalLabel = externalLabel then
        ExternalInsertionWickDiagram.dysonAmplitude
          ((ExternalInsertionDiagram.externalSupportFiberEquiv (Finset.subset_univ T)).symm p).1
          ε β g externalTime
      else 0)).trans ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Nat.add_sub_of_le hmn]
  simpa only [Nat.add_sub_cancel_left] using
    (externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
      ε β hβ g externalLabel externalTime m (n - m))

/-- The full arbitrary-external Dyson series is the product of its vacuum-free
part and the normalized vacuum partition series. -/
theorem externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    externalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [externalInsertionDysonSeries, vacuumFreeExternalInsertionDysonSeries,
    PowerSeries.coeff_mk]
  exact externalInsertionDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    ε β hβ g externalLabel externalTime n

/-- Partition-function normalization of the diagrammatic arbitrary-external Dyson series
removes exactly the pure-vacuum connected components. Distinct components
meeting the external sector need not be connected to one another. -/
theorem partitionFunctionNormalizedExternalInsertionDysonSeries_eq_vacuumFreeExternalInsertionDysonSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    partitionFunctionNormalizedExternalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime := by
  rw [partitionFunctionNormalizedExternalInsertionDysonSeries,
    Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  exact externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    ε β hβ g externalLabel externalTime

end Fermionic
end SecondQuantization
