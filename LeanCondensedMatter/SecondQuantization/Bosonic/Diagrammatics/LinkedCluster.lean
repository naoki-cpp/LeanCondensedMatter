import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.InteractionExpansion
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries

set_option linter.style.header false

/-!
# Bosonic interaction-vertex Dyson linked-cluster theorem

For a summable free Gibbs weight, each coefficient of the formal logarithm
is a connected sum over a finite family of vertices with arbitrary leg counts.
The mode type can be infinite. Convergence in the coupling is a separate question.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*} [DecidableEq Mode]

/-- Bosonic interaction-vertex Dyson Linked Cluster Theorem for the physical convergence-aware Gibbs
coefficients. -/
theorem factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) (n : ℕ) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (grandCanonicalGibbsDysonSeries ε β μ hs
            (Common.ladderInteractionOn Finset.univ create annihilate legs g)
            (fun k => dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain legs Finset.univ ε β μ hs g k β))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.vertexGraph.Connected},
        dysonThermalAmplitude legs ε β μ hs g d.1 β := by
  let w : ∀ {S : Finset (Fin n)}, Combinatorics.VertexDiagram (fun q => Fin (width q)) S → ℂ :=
    fun d => dysonThermalAmplitude legs ε β μ hs g d β
  have hfactor : ∀ {S : Finset (Fin n)} (d : Combinatorics.VertexDiagram (fun q => Fin (width q)) S),
      w d = ∏ B : d.vertexGraph.componentPartitionOn.parts, w (d.restrictComponent B.2) := by
    intro S d
    exact Common.vertexDysonAmplitude_eq_prod_components (Leg := fun q => Fin (width q)) g
      (Common.vertexTimeFactor ε legs)
      (Common.continuous_vertexTimeFactor ε legs)
      .boson (by intro h; cases h) (fun q l (_ : ℝ) => legs q l)
      (fun C D => Common.freeThermalPairValue .boson (fun i => ε i - μ) β C D
        (fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs C))
      (fun {_} d order => by
        unfold Combinatorics.VertexDiagram.orderedDataPairingEvaluation
        exact intervalIntegral.Continuous.measurableLocallyBounded continuous_const) d β
  let D := Combinatorics.VertexDiagram.connectedDecomposition (α := Fin n) (fun q => Fin (width q))
  let c : ∀ {T : Finset (Fin n)}, D.ConnectedObject T → ℂ := fun d => w d.1
  have hMoment :
      ∀ S : Finset (Fin n), PowerSeries.egfCoeff
          (grandCanonicalGibbsDysonSeries ε β μ hs
            (Common.ladderInteractionOn Finset.univ create annihilate legs g)
            (fun k => dysonCoeff_ladderInteractionOn_mem_grandCanonicalGibbsDomain legs Finset.univ ε β μ hs g k β))
          S.card = Finpartition.momentFromCumulant (D.connectedSum c) S := by
    intro S
    rw [← @Combinatorics.ConnectedDecomposition.sum_eq_momentFromCumulant _ _ _ _ D S
      (inferInstance : Fintype (Combinatorics.VertexDiagram (fun q => Fin (width q)) S))
      w c (fun d => hfactor d)]
    simpa only [PowerSeries.egfCoeff, coeff_grandCanonicalGibbsDysonSeries] using!
      factorial_mul_grandCanonicalGibbsDysonCoeff_ladderInteraction_eq_sum_dysonThermalAmplitude
        legs ε β μ hs g S β
  simpa only [Finset.card_univ, Fintype.card_fin] using!
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution
      (D.connectedSum c)
      (D.connectedSum_empty c) hMoment (s := (Finset.univ : Finset (Fin n))))

end
end Bosonic
end SecondQuantization
