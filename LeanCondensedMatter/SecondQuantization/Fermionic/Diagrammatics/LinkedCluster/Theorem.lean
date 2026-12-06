import LeanCondensedMatter.Math.RingTheory.PowerSeries.Replica
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Reindexing

set_option linter.style.header false

/-!
# Fermionic Dyson linked cluster theorem

The factorial-normalized Dyson moments are identified with the object moments of the multiplicative
field-vertex Wick-diagram decomposition. The statistics-independent formal power-series/connected-
decomposition theorem then yields the canonical formal Linked Cluster Theorem.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fermionic Dyson Linked Cluster Theorem. -/
theorem factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ)
    (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g)))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        wickDiagramAmplitude legs ε β g d.1 := by
  have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩).ne_empty
  let W := wickDiagramMultiplicativeWeight (N := n) heven legs ε β g
  have hZ :
      PowerSeries.constantCoeff
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) = 1 :=
    PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))
  have hMoment :
      Combinatorics.powerSeriesMomentSetFunction (α := Fin n)
          (PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) hZ =
        W.normalizedObjectMoment := by
    simpa only [W] using
      (dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
        (N := n) heven legs ε β g hZ)
  calc
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g)))) =
        W.connectedContribution (Finset.univ : Finset (Fin n)) := by
      simpa using
        (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica
          (Z := PowerSeries.normalizeByConstantCoeff
            (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g)))
          hZ (W := W) hMoment huniv)
    _ = ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
          wickDiagramAmplitude legs ε β g d.1 := by
      rfl

end Fermionic
end SecondQuantization
