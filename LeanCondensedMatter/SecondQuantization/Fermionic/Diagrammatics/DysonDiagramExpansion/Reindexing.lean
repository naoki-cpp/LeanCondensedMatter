import LeanCondensedMatter.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.Quartic.Wick.AmplitudeFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.Quartic.Wick.Amplitude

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

/-! ## Reindexing into a sum over `QuarticWickDiagram`s -/

/-- A diagram's fixed-order ordered-simplex contribution is the integral of its canonical pairing
evaluation after transport to the chosen vertex order. -/
theorem orderedSimplexContribution_eq_pairingEvaluation {N : ℕ} {S : Finset (Fin N)}
    (ε : Mode → ℝ) (β : ℝ) (d : QuarticWickDiagram Mode N S)
    (order : Common.QuarticVertexOrder S) :
    d.orderedSimplexContribution ε β order =
      intervalIntegral.orderedSimplexIntegral S.card β
        (fun τ => flatVertexLegPairingEvaluation ε β
          (fun i => d.vertexLabel (order i)) τ (d.pairingInOrder order)) := by
  rfl

/-- Summing fixed-order diagram contributions gives the vertex-label/pairing double sum in canonical
evaluator form. -/
theorem sum_vertexWeight_mul_orderedSimplexContribution_eq_pairingEvaluation
    {N : ℕ} {S : Finset (Fin N)}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (order : Common.QuarticVertexOrder S) :
    ∑ d : QuarticWickDiagram Mode N S,
        d.vertexWeight g * d.orderedSimplexContribution ε β order =
      ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
        ∑ pairing : Pairing (2 * S.card),
          intervalIntegral.orderedSimplexIntegral S.card β
            (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) :=
  calc
    ∑ d : QuarticWickDiagram Mode N S,
        d.vertexWeight g * d.orderedSimplexContribution ε β order =
      ∑ d : QuarticWickDiagram Mode N S,
        (fun x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) S.card =>
          (∏ i, g (x.1 i)) *
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ => flatVertexLegPairingEvaluation ε β x.1 τ x.2))
          (Common.quarticDiagramEquivOrderedData order d) :=
        Finset.sum_congr rfl fun d _ => by
          simp only [Common.quarticDiagramEquivOrderedData]
          rw [Common.QuarticDiagram.vertexWeight_eq_prod_vertexLabel_order d g order,
            orderedSimplexContribution_eq_pairingEvaluation]
          rfl
    _ = ∑ x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) S.card,
        (∏ i, g (x.1 i)) *
          intervalIntegral.orderedSimplexIntegral S.card β
            (fun τ => flatVertexLegPairingEvaluation ε β x.1 τ x.2) :=
        Equiv.sum_comp (Common.quarticDiagramEquivOrderedData order)
          (fun x : Common.OrderedQuarticDiagramData (QuarticVertexLabel Mode) S.card =>
            (∏ i, g (x.1 i)) *
              intervalIntegral.orderedSimplexIntegral S.card β
                (fun τ => flatVertexLegPairingEvaluation ε β x.1 τ x.2))
    _ = ∑ q : Fin S.card → QuarticVertexLabel Mode,
        ∑ pairing : Pairing (2 * S.card),
          (∏ i, g (q i)) *
            intervalIntegral.orderedSimplexIntegral S.card β
              (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) :=
        Fintype.sum_prod_type _
    _ = ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
        ∑ pairing : Pairing (2 * S.card),
          intervalIntegral.orderedSimplexIntegral S.card β
            (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) :=
        Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm

/-- Canonical direction of the Dyson-to-Wick-diagram expansion. -/
theorem dysonVertexMoment_quarticInteraction_eq_sum_quarticWickDiagramAmplitude (ε : Mode → ℝ)
    (β : ℝ) (g : QuarticVertexLabel Mode → ℂ) {N : ℕ} (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
        (PowerSeries.normalizeByConstantCoeff
          (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) S.card =
      ∑ d : QuarticWickDiagram Mode N S, quarticWickDiagramAmplitude ε β g d := by
  symm
  rw [dysonVertexMoment_quarticInteraction_eq_sum_vertexLabel_pairingEvaluation]
  calc
    (∑ d : QuarticWickDiagram Mode N S, quarticWickDiagramAmplitude ε β g d) =
        (-1 : ℂ) ^ S.card * ∑ order : Common.QuarticVertexOrder S,
          ∑ d : QuarticWickDiagram Mode N S,
            d.vertexWeight g * d.orderedSimplexContribution ε β order := by
      simp_rw [quarticWickDiagramAmplitude, mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = (-1 : ℂ) ^ S.card * ∑ order : Common.QuarticVertexOrder S,
          ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
            ∑ pairing : Pairing (2 * S.card),
              intervalIntegral.orderedSimplexIntegral S.card β
                (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) := by
      congr 1
      exact Finset.sum_congr rfl fun order _ =>
        sum_vertexWeight_mul_orderedSimplexContribution_eq_pairingEvaluation ε β g order
    _ = (S.card.factorial : ℂ) * (-1 : ℂ) ^ S.card *
          ∑ q : Fin S.card → QuarticVertexLabel Mode, (∏ i, g (q i)) *
            ∑ pairing : Pairing (2 * S.card),
              intervalIntegral.orderedSimplexIntegral S.card β
                (fun τ => flatVertexLegPairingEvaluation ε β q τ pairing) := by
      rw [Finset.sum_const, Finset.card_univ, Common.card_quarticVertexOrder]
      ring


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
      ∑ d : QuarticWickDiagram Mode N S, quarticWickDiagramAmplitude ε β g d
  rw [← dysonVertexMoment_quarticInteraction_eq_sum_quarticWickDiagramAmplitude ε β g S]
  rfl

end Fermionic
end SecondQuantization
