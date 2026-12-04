import LeanCondensedMatter.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight

set_option linter.style.header false

/-!
# Component evaluation of dependent-leg vertex diagrams

Signed ordered pairing evaluations with even leg fibers factor over connected components.
Vertex-local weights and sums of ordered-simplex integrals also factor when the integrand is local.
Neither result requires a fixed vertex arity or a flattened leg enumeration.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*}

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
