import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Factorization.ComponentEvaluation
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Dyson amplitudes of labelled vacuum diagrams

The scalar vertex evolution and the ordered pairing kernel are independent inputs.
Connected-component factorization uses the same simplex shuffle and vertex weights
for either statistics.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label Field : Type*} {N : ℕ}

/-- Dyson amplitude with an arbitrary scalar ordered pairing kernel and vertex time factor. -/
noncomputable def QuarticDiagram.dysonAmplitude
    (g : Label → ℂ) (f : Label → ℝ → ℂ)
    (P : ∀ {k : ℕ}, (Fin k → Label) → Pairing (2 * k) → (Fin k → ℝ) → ℂ)
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : QuarticVertexOrder S, intervalIntegral.orderedSimplexIntegral S.card t
      (fun τ => P (fun i => d.vertexLabel (order i)) (d.pairingInOrder order) τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)

/-- The Dyson amplitude is multiplicative over connected components when its pairing kernel
comes from local fields and is continuous in the assigned vertex times. -/
theorem QuarticDiagram.dysonAmplitude_eq_prod_components
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : Label → Fin 4 → ℝ → Field) (kernel : Field → Field → ℂ)
    (P : ∀ {k : ℕ}, (Fin k → Label) → Pairing (2 * k) → (Fin k → ℝ) → ℂ)
    (hP : ∀ (k : ℕ) (q : Fin k → Label) (p : Pairing (2 * k)) (τ : Fin k → ℝ),
      P q p τ = p.evaluation (p.weight s)
        (fun a b => kernel (orderedQuarticLegFamily (fun i l => field (q i) l (τ i)) a)
          (orderedQuarticLegFamily (fun i l => field (q i) l (τ i)) b)))
    (hc : ∀ (k : ℕ) (q : Fin k → Label) (p : Pairing (2 * k)), Continuous (P q p))
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) (t : ℝ) :
    d.dysonAmplitude g f P t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts, QuarticDiagram.dysonAmplitude g f P (d.restrictComponent B.2) t := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn t
      (fun order τ => P (fun i => d.vertexLabel (order i)) (d.pairingInOrder order) τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)
      (fun B order τ => P (fun i => (d.restrictComponent B.2).vertexLabel (order i))
        (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) order) τ *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (order i)) τ)
      (fun orders shuffle => by
        funext τ
        have hpair :
            P (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i))
              (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) τ =
            ∏ B : d.vertexGraph.componentPartitionOn.parts,
              P (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
                (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B))
                (shuffle.timeAssignment τ B) := by
          simp_rw [hP]
          exact d.pairingInOrder_evaluation_eq_prod_components s orders shuffle field kernel τ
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
        rw [hpair, htime]
        simp only [FamilySlotShuffleTo.ambientIntegrand, Finset.prod_mul_distrib])
      (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
        ((hc _ _ _).mul (continuous_sequenceTimeFactor f hf
          (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))
  unfold QuarticDiagram.dysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Multiplicative weight of time-integrated vacuum diagrams for any local pairing kernel. -/
noncomputable def dysonAmplitudeMultiplicativeWeight [Fintype Label]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : Label → Fin 4 → ℝ → Field) (kernel : Field → Field → ℂ)
    (P : ∀ {k : ℕ}, (Fin k → Label) → Pairing (2 * k) → (Fin k → ℝ) → ℂ)
    (hP : ∀ (k : ℕ) (q : Fin k → Label) (p : Pairing (2 * k)) (τ : Fin k → ℝ),
      P q p τ = p.evaluation (p.weight s)
        (fun a b => kernel (orderedQuarticLegFamily (fun i l => field (q i) l (τ i)) a)
          (orderedQuarticLegFamily (fun i l => field (q i) l (τ i)) b)))
    (hc : ∀ (k : ℕ) (q : Fin k → Label) (p : Pairing (2 * k)), Continuous (P q p))
    (t : ℝ) :
    MultiplicativeWeight
      (VertexDiagram.connectedDecomposition (α := Fin N) (fun _ : Label => Fin 4)) ℂ :=
  VertexDiagram.multiplicativeWeight
    (α := Fin N) (Leg := fun _ : Label => Fin 4)
    (fun d => QuarticDiagram.dysonAmplitude g f P d t)
    (fun d => QuarticDiagram.dysonAmplitude_eq_prod_components g f hf s field kernel P hP hc d t)

end Common
end SecondQuantization
