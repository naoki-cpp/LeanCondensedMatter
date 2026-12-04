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
whenever the pair kernel is local under the canonical component leg embeddings. -/
theorem QuarticDiagram.pairingInOrder_evaluation_eq_prod_components
    (s : Statistics) {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (pairValue : Fin (2 * (2 * S.card)) → Fin (2 * (2 * S.card)) → ℂ)
    (localPairValue : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      Fin (2 * (2 * (B : Finset (Fin N)).card)) →
      Fin (2 * (2 * (B : Finset (Fin N)).card)) → ℂ)
    (hvalue : ∀ B a b,
      let f := FiniteIndex.blockMap
        (by ring : 2 * (2 * B.1.card) = B.1.card * 4)
        (by ring : 2 * (2 * S.card) = S.card * 4)
        (fun i => shuffle.slotEquiv ⟨B, i⟩)
      pairValue (f a) (f b) = localPairValue B a b) :
    (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
        ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s) pairValue =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
          ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s)
          (localPairValue B) := by
  classical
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
    rw [q.pairingInOrder_eq_transport_orderedDataEquiv]
    change ((VertexDiagram.orderedDataEquiv order) q).2.partner (e T.card p) =
      e T.card ((e T.card).symm (((VertexDiagram.orderedDataEquiv order) q).2.partner (e T.card p)))
    exact ((e T.card).apply_symm_apply _).symm
  let f (B : d.vertexGraph.componentPartitionOn.parts) :=
    FiniteIndex.blockMap
      (by ring : 2 * (2 * B.1.card) = B.1.card * 4)
      (by ring : 2 * (2 * S.card) = S.card * 4)
      (fun i => shuffle.slotEquiv ⟨B, i⟩)
  have hmap (B : d.vertexGraph.componentPartitionOn.parts)
      (p : Fin (2 * (2 * B.1.card))) :
      e S.card (f B p) =
        d.componentOrderedLegEquiv orders shuffle ⟨B, e B.1.card p⟩ := by
    have hproj :
        orderedQuarticLegEquiv S.card (f B p) =
          (shuffle.slotEquiv ⟨B, (orderedQuarticLegEquiv B.1.card p).1⟩,
            (orderedQuarticLegEquiv B.1.card p).2) :=
      FiniteIndex.blockEquiv_blockMap _ _ _ p
    apply ofLex.injective
    exact congrArg (Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm hproj
  have hcoord (B : d.vertexGraph.componentPartitionOn.parts)
      (p : Lex (Σ _ : Fin B.1.card, Fin 4)) :
      (e S.card).symm (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
        f B ((e B.1.card).symm p) := by
    apply (e S.card).injective
    rw [Equiv.apply_symm_apply, hmap, Equiv.apply_symm_apply]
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
      exact hvalue B _ _)


end Common
end SecondQuantization
