import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered

set_option linter.style.header false

/-!
# Flattened quartic pairing evaluation

Transport the dependent-leg component factorization to the fixed-width quartic leg order.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- The scalar evaluation of an assembled ordered quartic pairing factors over connected components
for fields determined by a vertex label, a local leg, and the assigned time. -/
theorem QuarticDiagram.pairingInOrder_evaluation_eq_prod_components
    {Field : Type*} (s : Statistics) {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (field : Label → Fin 4 → ℝ → Field) (kernel : Field → Field → ℂ)
    (τ : Fin S.card → ℝ) :
    let value {k : ℕ} (q : Fin k → Label) (t : Fin k → ℝ) :=
      fun (a b : Fin (2 * (2 * k))) => kernel (orderedQuarticLegFamily (fun i l => field (q i) l (t i)) a)
        (orderedQuarticLegFamily (fun i l => field (q i) l (t i)) b)
    (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
        ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s)
        (value (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
          ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s)
          (value (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) (shuffle.timeAssignment τ B)) := by
  classical
  intro value
  let pairValue := value (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ
  let localPairValue := fun B : d.vertexGraph.componentPartitionOn.parts =>
    value (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) (shuffle.timeAssignment τ B)
  change (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
      ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s) pairValue =
    ∏ B : d.vertexGraph.componentPartitionOn.parts,
      (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
        ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s) (localPairValue B)
  let e (n : ℕ) : Fin (2 * (2 * n)) ≃ Lex (Σ _ : Fin n, Fin 4) :=
    (orderedQuarticLegEquiv n).trans ((Equiv.sigmaEquivProd (Fin n) (Fin 4)).symm.trans toLex)
  have hmono (n : ℕ) : StrictMono (e n) := by
    intro p q hpq
    change Sigma.Lex (· < ·) (fun _ : Fin n => (· < ·))
      (⟨(orderedQuarticLegEquiv n p).1, (orderedQuarticLegEquiv n p).2⟩ : Σ _ : Fin n, Fin 4)
      (⟨(orderedQuarticLegEquiv n q).1, (orderedQuarticLegEquiv n q).2⟩ : Σ _ : Fin n, Fin 4)
    rcases (FiniteIndex.blockEquiv_lt_iff
      (by ring : 2 * (2 * n) = n * 4) p q).1 hpq with h | ⟨h, hl⟩
    · exact Sigma.Lex.left _ _ h
    · change (orderedQuarticLegEquiv n p).1 = (orderedQuarticLegEquiv n q).1 at h
      rw [h]
      exact Sigma.Lex.right _ _ hl
  have heval {T : Finset (Fin N)} (q : QuarticDiagram Label N T)
      (order : QuarticVertexOrder T) (v : Fin (2 * (2 * T.card)) → Fin (2 * (2 * T.card)) → ℂ) :
      (q.pairingInOrder order).evaluation ((q.pairingInOrder order).weight s) v =
        (((VertexDiagram.orderedDataEquiv order) q).2).evaluation
          (((VertexDiagram.orderedDataEquiv order) q).2.weight s)
          (fun a b => v ((e T.card).symm a) ((e T.card).symm b)) := by
    refine BlochDeDominicis.PairingOn.evaluation_eq_of_partnerEquiv_strictMono s _ _
      (e T.card) ?_ (hmono T.card) v
    intro p
    exact ((e T.card).apply_symm_apply (((VertexDiagram.orderedDataEquiv order) q).2.partner (e T.card p))).symm
  let f (B : d.vertexGraph.componentPartitionOn.parts) :=
    FiniteIndex.blockMap
      (by ring : 2 * (2 * B.1.card) = B.1.card * 4)
      (by ring : 2 * (2 * S.card) = S.card * 4)
      (fun i => shuffle.slotEquiv ⟨B, i⟩)
  have hcoord (B : d.vertexGraph.componentPartitionOn.parts)
      (p : Lex (Σ _ : Fin B.1.card, Fin 4)) :
      (e S.card).symm (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
        f B ((e B.1.card).symm p) := by
    obtain ⟨i, l⟩ := p
    change (orderedQuarticLegEquiv S.card).symm (shuffle.slotEquiv ⟨B, i⟩, l) =
      f B ((orderedQuarticLegEquiv B.1.card).symm (i, l))
    simp only [f, FiniteIndex.blockMap, orderedQuarticLegEquiv, Equiv.apply_symm_apply]
  simp_rw [heval]
  simpa only [one_mul] using PairingOn.evaluation_eq_mul_prod_components
    (((VertexDiagram.orderedDataEquiv
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2)
    (fun B => ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
    (d.componentOrderedPairEquiv orders shuffle)
    _ (1 : ℂ)
    (fun B => (((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2).weight s)
    (fun a b => pairValue ((e S.card).symm a) ((e S.card).symm b))
    (fun B a b => localPairValue B ((e B.1.card).symm a) ((e B.1.card).symm b))
    (by
      rw [one_mul]
      exact BlochDeDominicis.PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq s _ _
        (d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle (fun _ => by decide)))
    (fun B pr => by
      rw [d.componentOrderedPairEquiv_apply orders shuffle B pr]
      simp only [hcoord]
      dsimp only [f, pairValue, localPairValue, value, orderedQuarticLegFamily]
      simp only [orderedQuarticLegEquiv, FiniteIndex.blockEquiv_blockMap,
        FamilySlotShuffleTo.timeAssignment_apply,
        d.restrictComponent_vertexLabel_assembleOrder orders shuffle B])


end Common
end SecondQuantization
