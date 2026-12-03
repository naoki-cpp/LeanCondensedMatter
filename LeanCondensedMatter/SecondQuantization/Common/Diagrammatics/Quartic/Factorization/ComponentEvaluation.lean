import LeanCondensedMatter.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Combinatorics.FintypeProduct
import LeanCondensedMatter.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Pairing.ComponentPairing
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
      pairValue (d.componentOrderedLeg shuffle B a) (d.componentOrderedLeg shuffle B b) =
        localPairValue B a b) :
    (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
        ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s) pairValue =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
          ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s)
          (localPairValue B) := by
  classical
  simpa only [one_mul] using PairingOn.evaluation_eq_mul_prod_components
    (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle))
    (fun B => QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B))
    (d.componentPairEquiv orders shuffle)
    ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s) (1 : ℂ)
    (fun B => (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s)
    pairValue localPairValue
    (by
      rw [one_mul]
      exact BlochDeDominicis.PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq s
        _ (fun B => QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B))
        (by
          have hcross {T : Finset (Fin N)} (q : QuarticDiagram Label N T)
              (order : QuarticVertexOrder T) :
              (q.pairingInOrder order).crossingCount =
                ((VertexDiagram.orderedDataEquiv order) q).2.crossingCount := by
            let e : Fin (2 * (2 * T.card)) ≃ Lex (Σ _ : Fin T.card, Fin 4) :=
              (orderedQuarticLegEquiv T.card).trans
                ((Equiv.sigmaEquivProd (Fin T.card) (Fin 4)).symm.trans toLex)
            rw [q.pairingInOrder_eq_transport_orderedDataEquiv]
            apply PairingOn.crossingCount_eq_of_partnerEquiv_strictMono _ _ e
            · intro p
              change ((VertexDiagram.orderedDataEquiv order) q).2.partner (e p) =
                e (e.symm (((VertexDiagram.orderedDataEquiv order) q).2.partner (e p)))
              exact (e.apply_symm_apply _).symm
            · intro p q hpq
              change Sigma.Lex (· < ·) (fun _ : Fin T.card => (· < ·))
                (⟨(orderedQuarticLegEquiv T.card p).1, (orderedQuarticLegEquiv T.card p).2⟩ :
                  Σ _ : Fin T.card, Fin 4)
                (⟨(orderedQuarticLegEquiv T.card q).1, (orderedQuarticLegEquiv T.card q).2⟩ :
                  Σ _ : Fin T.card, Fin 4)
              rcases (FiniteIndex.blockEquiv_lt_iff
                (by ring : 2 * (2 * T.card) = T.card * 4) p q).1 hpq with h | ⟨h, hl⟩
              · exact Sigma.Lex.left _ _ h
              · change (orderedQuarticLegEquiv T.card p).1 =
                  (orderedQuarticLegEquiv T.card q).1 at h
                rw [h]
                exact Sigma.Lex.right _ _ hl
          simp_rw [hcross]
          exact d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle
            (fun _ => by decide)))
    (fun B pr => by
      rw [d.componentPairEquiv_apply orders shuffle B pr]
      exact hvalue B pr.1.1 pr.1.2)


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
