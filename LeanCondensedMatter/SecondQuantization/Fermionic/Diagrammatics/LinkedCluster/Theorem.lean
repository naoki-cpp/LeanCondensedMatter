import LeanCondensedMatter.Math.RingTheory.PowerSeries.Replica
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Reindexing

set_option linter.style.header false

/-!
# Fermionic Dyson linked cluster theorem

The factorial-normalized Dyson moments are identified with the object moments of the multiplicative
quartic Wick-diagram decomposition. The statistics-independent formal power-series/connected-
decomposition theorem then yields the canonical formal Linked Cluster Theorem.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fermionic Dyson Linked Cluster Theorem. -/
theorem factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedQuarticWickDiagramAmplitude
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g)))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        quarticWickDiagramAmplitude ε β g d.1 := by
  have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩).ne_empty
  let W := quarticWickDiagramMultiplicativeWeight (N := n) ε β g
  have hZ :
      PowerSeries.constantCoeff
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) = 1 :=
    PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β (quarticInteraction g))
  have hMoment :
      Combinatorics.powerSeriesMomentSetFunction (α := Fin n)
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g))) hZ =
        W.normalizedObjectMoment := by
    simpa only [W] using
      (dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
        (N := n) ε β g hZ)
  calc
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g)))) =
        W.connectedContribution (Finset.univ : Finset (Fin n)) := by
      simpa using
        (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica
          (Z := PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (quarticInteraction g)))
          hZ (W := W) hMoment huniv)
    _ = ∑ d : {d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
          quarticWickDiagramAmplitude ε β g d.1 := by
      rfl

end Fermionic
end SecondQuantization
