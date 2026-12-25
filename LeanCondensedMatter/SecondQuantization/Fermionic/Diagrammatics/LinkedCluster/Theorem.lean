import LeanCondensedMatter.Math.RingTheory.PowerSeries.Replica
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion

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

/-- The formal logarithm of `Z/Z₀` selects connected fermionic vacuum
diagrams. The vertices are labelled, hence the factor `n!` on the coefficient. -/
theorem factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ)
    (n : ℕ) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g)))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.vertexGraph.Connected},
        wickDiagramAmplitude legs ε β g d.1 := by
  simpa only [Finset.card_univ, Fintype.card_fin, Combinatorics.VertexDiagram.connectedSum] using!
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution_replica
      (Combinatorics.VertexDiagram.connectedSum (α := Fin n) (Leg := fun q => Fin (width q))
        (fun d => wickDiagramAmplitude legs ε β g d))
      (Combinatorics.VertexDiagram.connectedSum_empty _)
      (dysonPartitionSeriesMoment_eq_momentFromCumulant heven legs ε β g)
      (s := (Finset.univ : Finset (Fin n))))

end Fermionic
end SecondQuantization
