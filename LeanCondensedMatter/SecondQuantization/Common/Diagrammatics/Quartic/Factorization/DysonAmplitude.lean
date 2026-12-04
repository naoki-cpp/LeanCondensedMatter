import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Dyson amplitudes of labelled vacuum diagrams

The scalar vertex evolution and the local field contraction are independent inputs.
Connected-component factorization uses the same simplex shuffle for arbitrary even-leg vertices.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {α Label Field : Type*} {Leg : Label → Type*}
  [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]

/-- Dyson amplitude with local fields and scalar vertex evolution on arbitrary labelled vertices. -/
noncomputable def vertexDysonAmplitude
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Fin S.card ≃ ↥S, intervalIntegral.orderedSimplexIntegral S.card t
      (fun τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)

/-- The Dyson amplitude factors over connected components for even-leg vertices and continuous
ordered integrands. -/
theorem vertexDysonAmplitude_eq_prod_components [DecidableEq α]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      Continuous (orderedVertexPairingEvaluation s field kernel e order))
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) :
    vertexDysonAmplitude g f s field kernel d t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        vertexDysonAmplitude g f s field kernel (d.restrictComponent B.2) t := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn t
      (fun order τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)
      (fun B order τ => orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2) order τ *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (order i)) τ)
      (fun orders shuffle => by
        funext τ
        have htime :
            sequenceTimeFactor f
              (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ =
            ∏ B : d.vertexGraph.componentPartitionOn.parts,
              sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
                (shuffle.timeAssignment τ B) := by
          unfold sequenceTimeFactor
          rw [← Equiv.prod_comp shuffle.slotEquiv, Finset.prod_sigma']
          apply Fintype.prod_congr
          intro x
          obtain ⟨B, i⟩ := x
          simp only [FamilySlotShuffleTo.timeAssignment_apply]
          rw [← d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i]
        rw [orderedVertexPairingEvaluation_eq_prod_components heven s field kernel d orders shuffle τ, htime]
        simp only [FamilySlotShuffleTo.ambientIntegrand, FamilySlotShuffleTo.timeAssignment, Finset.prod_mul_distrib])
      (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
        ((hc _ order).mul (continuous_sequenceTimeFactor f hf
          (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))
  unfold vertexDysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Multiplicative weight of integrated vacuum diagrams with arbitrary even local leg types. -/
noncomputable def dysonAmplitudeMultiplicativeWeight [DecidableEq α] [Fintype Label]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      Continuous (orderedVertexPairingEvaluation s field kernel e order))
    (t : ℝ) : MultiplicativeWeight (VertexDiagram.connectedDecomposition (α := α) Leg) ℂ :=
  VertexDiagram.multiplicativeWeight
    (fun d => vertexDysonAmplitude g f s field kernel d t)
    (fun d => vertexDysonAmplitude_eq_prod_components heven g f hf s field kernel hc d t)

end Common
end SecondQuantization
