import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.Theorem
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticLinkedCluster

set_option linter.style.header false

/-!
# Analytic fermionic linked-cluster theorem

The perturbation layer identifies analytic logarithmic derivatives with coefficients of the formal
Dyson logarithm. This diagrammatic endpoint composes that bridge with the formal connected-diagram
theorem.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Analytic fermionic Dyson linked-cluster theorem: derivatives of the local normalized log
partition function are sums of connected interaction-vertex Wick-diagram amplitudes. -/
theorem iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) {β : ℝ} (hβ : 0 ≤ β) (g : Label → ℂ)
    (n : ℕ) :
    iteratedDeriv n
        (Common.analyticNormalizedLogPartitionFunction
          (fermionEnergy ε) β (Common.ladderInteractionOn Finset.univ create annihilate legs g)) 0 =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.vertexGraph.Connected},
        wickDiagramAmplitude legs ε β g d.1 := by
  rw [Common.iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_factorial_mul_coeff
    (fermionEnergy ε) hβ (Common.ladderInteractionOn Finset.univ create annihilate legs g) n]
  exact factorial_mul_coeff_dysonFormalLogPartitionFunction_eq_sum_connectedWickDiagramAmplitude
    heven legs ε β g n

end
end Fermionic
end SecondQuantization
