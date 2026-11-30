import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.FixedExternalFiberSum
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumFiberShuffleIntegral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalVacuumShuffleIntegral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

set_option linter.style.header false

/-!
# Vacuum-free arbitrary-external Dyson series

Fixing the size of the external-support slots at interaction order m + k
separates the sum over diagram fibers into an order-m vacuum-free external
coefficient and an order-k normalized vacuum coefficient. Summing over all
support cardinalities gives the Cauchy convolution for Dyson coefficients.
The corresponding formal Dyson series factors into vacuum-free external
insertions and the normalized vacuum partition series. Cancelling the
vacuum factor removes only pure-vacuum components, not disconnected
components that each meet the external sector.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Reordering the two subtype predicates retains precisely the fixed-label
vacuum-free diagrams. -/
private def vacuumFreeFixedExternalSubtypeEquiv {E m : ℕ}
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode) :
    {d : {d : ExternalInsertionWickDiagram Mode E m //
      HasNoVacuumComponent d.vertexGraph} // d.1.externalLabel = externalLabel} ≃
      VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel where
  toFun d := ⟨⟨d.1.1, d.2⟩, d.1.2⟩
  invFun d := ⟨⟨d.1.1, d.2⟩, d.1.2⟩
  left_inv d := by
    rcases d with ⟨⟨d, hd⟩, hl⟩
    rfl
  right_inv d := by
    rcases d with ⟨⟨d, hl⟩, hd⟩
    rfl

open Classical in
/-- A fixed-external-label vacuum-free diagram sum is the same as the
unrestricted vacuum-free sum with an exact external-label indicator.
The weight may already impose an independent condition, such as fixing
the physical external-component partition. -/
theorem sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    {E m : ℕ} {M : Type*} [AddCommMonoid M]
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    [Fintype (VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel)]
    (weight : ExternalInsertionWickDiagram Mode E m → M) :
    (∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel,
      weight d.1.1) =
      ∑ ext : {d : ExternalInsertionWickDiagram Mode E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then weight ext.1 else 0 := by
  classical
  let X := {d : ExternalInsertionWickDiagram Mode E m //
    HasNoVacuumComponent d.vertexGraph}
  let P : X → Prop := fun d => d.1.externalLabel = externalLabel
  let e := vacuumFreeFixedExternalSubtypeEquiv (Mode := Mode) (m := m) externalLabel
  calc
    _ = ∑ d : {d : X // P d}, weight d.1.1 := by
      exact (Equiv.sum_comp e
        (fun d : VacuumFreeFixedExternalInsertionWickDiagram Mode E m externalLabel =>
          weight d.1.1)).symm
    _ = _ := by
      simpa only [Finset.sum_filter] using
        (Finset.sum_subtype
          (p := P) ((Finset.univ : Finset X).filter P)
          (fun _ => by simp) (fun ext : X => weight ext.1)).symm

open Classical in
theorem vacuumFreeExternalInsertionDysonCoefficient_eq_sum_if
    {E m : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    vacuumFreeExternalInsertionDysonCoefficient ε β g externalLabel externalTime m =
      ∑ ext : {d : ExternalInsertionWickDiagram Mode E m //
        HasNoVacuumComponent d.vertexGraph},
        if ext.1.externalLabel = externalLabel then
          ext.1.dysonAmplitude ε β g externalTime else 0 := by
  unfold vacuumFreeExternalInsertionDysonCoefficient
  exact sum_vacuumFreeFixedExternalInsertionWickDiagram_eq_sum_if
    externalLabel (fun d => d.dysonAmplitude ε β g externalTime)

open Classical in
/-- The sum over all fixed-cardinality external-support fibers is one factor
of the Cauchy convolution with the normalized vacuum Dyson series. -/
theorem externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (m k : ℕ) :
    (∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (m + k))),
      ∑ p : {ext : ExternalInsertionDiagram
        (ExternalFieldLabel Mode) (QuarticVertexLabel Mode) E (m + k) T //
        HasNoVacuumComponent ext.vertexGraph} ×
        QuarticDiagram (QuarticVertexLabel Mode) (m + k)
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
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
  classical
  rw [externalInsertionDysonCoefficient_powersetCard_eq_sum_standardizedSupportShuffle]
  let X := {d : ExternalInsertionWickDiagram Mode E m //
    HasNoVacuumComponent d.vertexGraph}
  let Y := OrderedQuarticDiagramData (QuarticVertexLabel Mode) k
  let vacuum : Y → ℂ := fun x =>
    (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
      intervalIntegral.orderedSimplexIntegral k β
        (fun σ => flatVertexLegPairingEvaluation ε β x.1 σ x.2)
  let shuffled : SlotShuffle m k → X → Y → ℂ := fun shuffle ext x =>
    intervalIntegral.orderedSimplexIntegral (m + k) β
      (shuffle.integrand
        (fun σ => ext.1.dysonFixedTimeAmplitude ε β g externalTime σ)
        (fun σ => (-1 : ℂ) ^ k * (∏ i : Fin k, g (x.1 i)) *
          flatVertexLegPairingEvaluation ε β x.1 σ x.2))
  calc
    (∑ shuffle : SlotShuffle m k,
      ∑ q : X × Y,
        let d : ExternalInsertionWickDiagram Mode E (m + k) :=
          ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ shuffle.leftSlots)).symm
            ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
              (E := E) shuffle).symm q)).1
        if d.externalLabel = externalLabel then
          d.dysonAmplitude ε β g externalTime else 0) =
        ∑ shuffle : SlotShuffle m k,
          ∑ ext : X, ∑ x : Y,
            if ext.1.externalLabel = externalLabel then
              shuffled shuffle ext x else 0 := by
      apply Finset.sum_congr rfl
      intro shuffle _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ext _
      apply Finset.sum_congr rfl
      intro x _
      have hl :
          ((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
            ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
              (E := E) shuffle).symm (ext, x))).1.externalLabel =
            ext.1.externalLabel := rfl
      dsimp only
      rw [hl]
      split_ifs with h
      · exact externalInsertionStandardizedSupportFiber_dysonAmplitude_eq_shuffleIntegral
          ε β hβ g shuffle (ext, x) externalTime
      · rfl
    _ = ∑ ext : X, ∑ x : Y,
          ∑ shuffle : SlotShuffle m k,
            if ext.1.externalLabel = externalLabel then
              shuffled shuffle ext x else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ext _
      rw [Finset.sum_comm]
    _ = ∑ ext : X, ∑ x : Y,
          if ext.1.externalLabel = externalLabel then
            ext.1.dysonAmplitude ε β g externalTime * vacuum x else 0 := by
      apply Finset.sum_congr rfl
      intro ext _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ext.1.externalLabel = externalLabel
      · simp only [h, ite_true]
        exact sum_slotShuffleExternalInsertionDysonIntegral_eq_mul_orderedVacuum
          ε β g externalTime ext.1 x
      · simp only [h, ite_false, Finset.sum_const_zero]
    _ = (∑ ext : X,
          if ext.1.externalLabel = externalLabel then
            ext.1.dysonAmplitude ε β g externalTime else 0) *
        (∑ x : Y, vacuum x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ext _
      simp only [Finset.mul_sum, ite_mul, zero_mul]
    _ = vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
        PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
      rw [← vacuumFreeExternalInsertionDysonCoefficient_eq_sum_if,
        show (∑ x : Y, vacuum x) =
          PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) from
            sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
              ε β g k]

open Classical in
/-- The arbitrary-external Dyson coefficient is the Cauchy convolution of
vacuum-free external-insertion coefficients and normalized vacuum coefficients. -/
theorem externalInsertionDysonCoefficient_eq_sum_vacuumFree_mul_normalizedDysonPartitionCoeff
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionDysonCoefficient ε β g externalLabel externalTime n =
      ∑ m ∈ Finset.range (n + 1),
        vacuumFreeExternalInsertionDysonCoefficient
          ε β g externalLabel externalTime m *
          PowerSeries.coeff (n - m) (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) := by
  classical
  rw [externalInsertionDysonCoefficient_eq_sum_powersetCard_externalSupportFiber]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by
    simpa [Nat.lt_succ_iff] using hm
  let k := n - m
  have hmk : m + k = n := Nat.add_sub_of_le hmn
  rw [← hmk]
  simpa only [Nat.add_sub_cancel_left] using
    (externalInsertionFixedCardinalityFiberSum_eq_cauchyFactor
      ε β hβ g externalLabel externalTime m k)

/-- The full arbitrary-external Dyson series is the product of its vacuum-free
part and the normalized vacuum partition series. -/
theorem externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    externalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime *
        PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g)) := by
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
    (externalLabel : Fin (2 * E) → ExternalFieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    partitionFunctionNormalizedExternalInsertionDysonSeries ε β g externalLabel externalTime =
      vacuumFreeExternalInsertionDysonSeries ε β g externalLabel externalTime := by
  rw [partitionFunctionNormalizedExternalInsertionDysonSeries]
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β (quarticInteraction g))]
    exact one_ne_zero
  · exact externalInsertionDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
      ε β hβ g externalLabel externalTime

end Fermionic
end SecondQuantization
