import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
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

/-- Canonical direction of the Dyson-to-Wick-diagram expansion. -/
theorem dysonVertexMoment_fieldInteraction_eq_sum_wickDiagramAmplitude
    {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) (ε : Mode → ℝ)
    (β : ℝ) (g : Label → ℂ) {N : ℕ} (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) S.card =
      ∑ d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S, wickDiagramAmplitude r legs ε β g d := by
  rw [PowerSeries.egfCoeff, ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff r legs ε β g S.card]
  symm
  unfold wickDiagramAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData r]
  simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one]
  rfl


/-! ## Normalized partition-series moments -/

open scoped BigOperators

/-- The normalized fermionic Dyson partition-series moments are precisely the normalized
object moments of the field-vertex Wick-diagram connected decomposition. -/
theorem dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
    {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {N : ℕ}
    (hZ : PowerSeries.constantCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) = 1) :
    Combinatorics.powerSeriesMomentSetFunction (α := Fin N)
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) hZ =
      (wickDiagramMultiplicativeWeight (N := N) r legs ε β g).normalizedObjectMoment := by
  rw [Combinatorics.powerSeriesMomentSetFunction_eq_iff]
  intro S
  change
    (S.card.factorial : ℂ) *
        PowerSeries.coeff S.card
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) =
      ∑ d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S, wickDiagramAmplitude r legs ε β g d
  rw [← dysonVertexMoment_fieldInteraction_eq_sum_wickDiagramAmplitude r legs ε β g S]
  rfl

end Fermionic
end SecondQuantization
