import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

set_option linter.style.header false

/-!
# Dyson diagram expansion: reindexing and normalized moments

The reindexing layer consumes the canonical `flatVertexLegPairingEvaluation` API. Expanded
crossing-weight times pair-product expressions are intentionally kept out of this boundary.
The factorial-normalized partition-series moments are identified with the multiplicative
field-vertex Wick-diagram object moments.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-! ## Reindexing into a sum over labelled vacuum diagrams -/

/-- Canonical direction of the Dyson-to-Wick-diagram expansion for even local widths. -/
theorem dysonVertexMoment_fieldInteraction_eq_sum_wickDiagramAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode) (ε : Mode → ℝ)
    (β : ℝ) (g : Label → ℂ) {N : ℕ} (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) S.card =
      ∑ d : VertexDiagram (fun q => Fin (width q)) S, wickDiagramAmplitude legs ε β g d := by
  rw [PowerSeries.egfCoeff,
    Common.coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation]
  have h := finiteGibbsExpectation_dysonCoeff_fieldInteraction_eq_sum_pairing_explicitMu
    heven legs ε β 0 g S.card
  simp only [sub_zero] at h
  rw [h]
  unfold wickDiagramAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData]
  simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one]

/-- Fixed-width compatibility for the external/vacuum support-fiber decomposition. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) (k : ℕ) :
    (∑ x : VertexDiagram.FlatOrderedData r Label k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation r legs ε β x.1 σ x.2)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) := by
  classical
  have h := dysonVertexMoment_fieldInteraction_eq_sum_wickDiagramAmplitude
    (width := fun _ : Label => 2 * r) (fun _ => dvd_mul_right 2 r)
    legs ε β g (Finset.univ : Finset (Fin k))
  rw [PowerSeries.egfCoeff, Finset.card_univ, Fintype.card_fin] at h
  unfold wickDiagramAmplitude at h
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData r] at h
  simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one,
    Finset.card_univ, Fintype.card_fin] at h
  have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  apply mul_left_cancel₀ hfac
  exact h.symm

/-! ## Normalized partition-series moments -/

open scoped BigOperators

/-- The normalized fermionic Dyson partition-series moments are precisely the normalized
object moments of the field-vertex Wick-diagram connected decomposition. -/
theorem dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {N : ℕ}
    (hZ : PowerSeries.constantCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) = 1) :
    Combinatorics.powerSeriesMomentSetFunction (α := Fin N)
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) hZ =
      (wickDiagramMultiplicativeWeight (N := N) heven legs ε β g).normalizedObjectMoment := by
  rw [Combinatorics.powerSeriesMomentSetFunction_eq_iff]
  intro S
  change
    (S.card.factorial : ℂ) *
        PowerSeries.coeff S.card
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) =
      ∑ d : Combinatorics.VertexDiagram (fun q => Fin (width q)) S, wickDiagramAmplitude legs ε β g d
  rw [← dysonVertexMoment_fieldInteraction_eq_sum_wickDiagramAmplitude heven legs ε β g S]
  rfl

end Fermionic
end SecondQuantization
