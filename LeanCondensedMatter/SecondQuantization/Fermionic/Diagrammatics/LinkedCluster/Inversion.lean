import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion

set_option linter.style.header false

/-!
# Fermionic Dyson linked-cluster theorem via cumulant inversion

An independent kernel-checked proof of the canonical connected-diagram result using finite-set
cumulant inversion instead of the replica method. The statistics-independent
`Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution` already expresses the
cumulant-to-connected step, so no fermionic cumulant wrapper is needed.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The fermionic Dyson linked-cluster theorem obtained independently through moment–cumulant
inversion. Kept as a checked example because the canonical public theorem uses replica counting. -/
example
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
