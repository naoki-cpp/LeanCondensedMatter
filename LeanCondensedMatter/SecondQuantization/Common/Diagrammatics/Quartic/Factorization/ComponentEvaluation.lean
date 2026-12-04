import LeanCondensedMatter.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Combinatorics.FintypeProduct
import LeanCondensedMatter.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight

set_option linter.style.header false

/-!
# Statistics-generic component factorization of quartic amplitudes

`PairingOn.evaluation` is the unique scalar evaluator for a perfect pairing. For an assembled quartic
diagram, the general crossing-parity and evaluation factorization theorems give the
product of component evaluations when the pair kernel is local.

The vertex-local product with its Dyson sign and the sum of ordered-simplex integrals
also factor over components.

Concrete Bosonic/Fermionic consumers only need to supply their local pair-kernel compatibility.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- Signed ordered pairing evaluation factors over components of a dependent-leg diagram
with even leg fibers, provided the oriented kernel agrees on component-local endpoints. -/
theorem vertexDiagram_orderedData_evaluation_eq_prod_components
    {α : Type*} [DecidableEq α] {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (s : Statistics) {S : Finset α} (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (pairValue : Lex (Σ i : Fin S.card,
      Leg (d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i))) →
      Lex (Σ i : Fin S.card,
        Leg (d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i))) → ℂ)
    (localPairValue : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      Lex (Σ i : Fin B.1.card, Leg ((d.restrictComponent B.2).vertexLabel (orders B i))) →
      Lex (Σ i : Fin B.1.card, Leg ((d.restrictComponent B.2).vertexLabel (orders B i))) → ℂ)
    (hvalue : ∀ B a b,
      pairValue (d.componentOrderedLegEquiv orders shuffle ⟨B, a⟩)
        (d.componentOrderedLegEquiv orders shuffle ⟨B, b⟩) = localPairValue B a b) :
    let P := ((VertexDiagram.orderedDataEquiv
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2
    P.evaluation (P.weight s) pairValue =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        let Q := ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2
        Q.evaluation (Q.weight s) (localPairValue B) := by
  classical
  dsimp only
  simpa only [one_mul] using PairingOn.evaluation_eq_mul_prod_components
    (((VertexDiagram.orderedDataEquiv
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2)
    (fun B => ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
    (d.componentOrderedPairEquiv orders shuffle)
    _ (1 : ℂ)
    (fun B => (((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2).weight s)
    pairValue localPairValue
    (by
      rw [one_mul]
      exact BlochDeDominicis.PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq s _ _
        (d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle heven))
    (fun B pr => by
      rw [d.componentOrderedPairEquiv_apply orders shuffle B pr]
      exact hvalue B pr.1.1 pr.1.2)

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
    apply Sigma.ext
    · change (orderedQuarticLegEquiv S.card (f B p)).1 = _
      rw [hproj]
      rfl
    · change HEq (orderedQuarticLegEquiv S.card (f B p)).2
        (orderedQuarticLegEquiv B.1.card p).2
      rw [hproj]
  have hcoord (B : d.vertexGraph.componentPartitionOn.parts)
      (p : Lex (Σ _ : Fin B.1.card, Fin 4)) :
      (e S.card).symm (d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩) =
        f B ((e B.1.card).symm p) := by
    apply (e S.card).injective
    rw [Equiv.apply_symm_apply, hmap, Equiv.apply_symm_apply]
  simp_rw [heval]
  apply vertexDiagram_orderedData_evaluation_eq_prod_components s d orders shuffle
    (fun _ => by decide)
  intro B a b
  simp only [hcoord]
  exact hvalue B _ _

/-- Vertex-order integration preserves multiplicativity of a component-local integrand,
including the Dyson sign and vertex weights. -/
theorem vertexDiagram_integratedAmplitude_eq_prod_components
    {α : Type*} [DecidableEq α] {Leg : Label → Type*}
    (β : ℝ) (g : Label → ℂ)
    (I : ∀ {T : Finset α}, VertexDiagram Leg T →
      (Fin T.card ≃ ↥T) → (Fin T.card → ℝ) → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S)
    (hshuffle : ∀ (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
        (τ : Fin S.card → ℝ),
      I d (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          I (d.restrictComponent B.2) (orders B) (shuffle.timeAssignment τ B))
    (hlocal : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      ∀ order : (Fin (B : Finset α).card ≃ ↥(B : Finset α)),
        intervalIntegral.MeasurableLocallyBounded (I (d.restrictComponent B.2) order)) :
    (-1 : ℂ) ^ S.card * d.vertexWeight g *
      (∑ order : (Fin S.card ≃ ↥S), intervalIntegral.orderedSimplexIntegral S.card β (I d order)) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((-1 : ℂ) ^ (B : Finset α).card *
          (d.restrictComponent B.2).vertexWeight g *
          ∑ order : (Fin (B : Finset α).card ≃ ↥(B : Finset α)),
            intervalIntegral.orderedSimplexIntegral (B : Finset α).card β
              (I (d.restrictComponent B.2) order)) := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn β
      (fun order => I d order)
      (fun B order => I (d.restrictComponent B.2) order)
      (fun orders shuffle => funext (hshuffle orders shuffle))
      hlocal
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

end Common
end SecondQuantization
