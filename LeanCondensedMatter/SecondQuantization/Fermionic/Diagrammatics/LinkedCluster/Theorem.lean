import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion

set_option linter.style.header false

/-!
# Fermionic Dyson linked cluster theorem

The Dyson moments are partition sums of connected Wick amplitudes. Cumulant
inversion identifies the connected sums with the coefficients of the formal logarithm.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The formal logarithm of `Z/Z₀` selects connected fermionic vacuum
diagrams. The vertices are labelled, hence the factor `n!` on the coefficient. -/
theorem factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ)
    (n : ℕ) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff
            (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β
              (Common.ladderInteractionOn Finset.univ create annihilate legs g)))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.vertexGraph.Connected},
        wickDiagramAmplitude legs ε β g d.1 := by
  let D := Combinatorics.VertexDiagram.connectedDecomposition (α := Fin n) (fun q => Fin (width q))
  simpa only [Finset.card_univ, Fintype.card_fin] using!
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution
      (D.connectedSum (fun d => wickDiagramAmplitude legs ε β g d.1))
      (D.connectedSum_empty _)
      (dysonPartitionSeriesMoment_eq_momentFromCumulant heven legs ε β g)
      (s := (Finset.univ : Finset (Fin n))))

end Fermionic
end SecondQuantization
