import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

set_option linter.style.header false

/-!
# Dyson diagram expansion: reindexing and normalized moments

The reindexing layer consumes the canonical `flatVertexLegPairingEvaluation` API. Expanded
crossing-weight times pair-product expressions are intentionally kept out of this boundary.
The factorial-normalized partition-series moments are identified with the multiplicative
quartic Wick-diagram object moments.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-! ## Reindexing into a sum over labelled vacuum diagrams -/

/-- Canonical direction of the Dyson-to-Wick-diagram expansion. -/
theorem dysonVertexMoment_quarticInteraction_eq_sum_quarticWickDiagramAmplitude (ε : Mode → ℝ)
    (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) {N : ℕ} (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) S.card =
      ∑ d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4) S, quarticWickDiagramAmplitude ε β g d := by
  rw [PowerSeries.egfCoeff, ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff ε β g S.card]
  symm
  unfold quarticWickDiagramAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData]
  simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one]
  rfl


/-! ## Normalized partition-series moments -/

open scoped BigOperators

/-- The normalized fermionic Dyson partition-series moments are precisely the normalized
object moments of the quartic Wick-diagram connected decomposition. -/
theorem dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) {N : ℕ}
    (hZ : PowerSeries.constantCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) = 1) :
    Combinatorics.powerSeriesMomentSetFunction (α := Fin N)
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) hZ =
      (quarticWickDiagramMultiplicativeWeight (N := N) ε β g).normalizedObjectMoment := by
  rw [Combinatorics.powerSeriesMomentSetFunction_eq_iff]
  intro S
  change
    (S.card.factorial : ℂ) *
        PowerSeries.coeff S.card
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) =
      ∑ d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4) S, quarticWickDiagramAmplitude ε β g d
  rw [← dysonVertexMoment_quarticInteraction_eq_sum_quarticWickDiagramAmplitude ε β g S]
  rfl

end Fermionic
end SecondQuantization
