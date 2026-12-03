import LeanCondensedMatter.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Combinatorics.FintypeProduct
import LeanCondensedMatter.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Components.ComponentRestriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Pairing.ComponentPairing
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentCrossing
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
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (pairValue : Fin (2 * (2 * S.card)) → Fin (2 * (2 * S.card)) → ℂ)
    (localPairValue : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      Fin (2 * (2 * (B : Finset (Fin N)).card)) →
      Fin (2 * (2 * (B : Finset (Fin N)).card)) → ℂ)
    (hvalue : ∀ B a b,
      pairValue (d.componentOrderedLeg shuffle B a) (d.componentOrderedLeg shuffle B b) =
        localPairValue B a b) :
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).evaluation
        ((d.pairingInOrder (d.assembleVertexOrder orders shuffle)).weight s) pairValue =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((d.restrictComponent B.2).pairingInOrder (orders B)).evaluation
          (((d.restrictComponent B.2).pairingInOrder (orders B)).weight s)
          (localPairValue B) := by
  classical
  simpa only [one_mul] using PairingOn.evaluation_eq_mul_prod_components
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
    (fun B => (d.restrictComponent B.2).pairingInOrder (orders B))
    (d.componentPairEquiv orders shuffle)
    ((d.pairingInOrder (d.assembleVertexOrder orders shuffle)).weight s) (1 : ℂ)
    (fun B => ((d.restrictComponent B.2).pairingInOrder (orders B)).weight s)
    pairValue localPairValue
    (by
      rw [one_mul]
      exact BlochDeDominicis.PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq s
        _ (fun B => (d.restrictComponent B.2).pairingInOrder (orders B))
        (PairingOn.crossingCount_mod_two_eq_sum_localCrossingCount_of_even_fiber
          (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
          (fun B => (d.restrictComponent B.2).pairingInOrder (orders B))
          (d.componentPairEquiv orders shuffle)
          (d.componentOrderedLeg shuffle) (d.componentOrderedLeg_strictMono shuffle)
          (d.componentPairEquiv_apply orders shuffle)
          (fun B => (orderedQuarticLegEquiv (B : Finset (Fin N)).card).trans
            (Equiv.sigmaEquivProd (Fin (B : Finset (Fin N)).card) (Fin 4)).symm)
          (fun B C hBC p q r hqr => by
            have hcmp (x : Fin (2 * (2 * (C : Finset (Fin N)).card))) :
                d.componentOrderedLeg shuffle C x < d.componentOrderedLeg shuffle B p ↔
                  shuffle.slotEquiv ⟨C, (orderedQuarticLegEquiv _ x).1⟩ <
                    shuffle.slotEquiv ⟨B, (orderedQuarticLegEquiv _ p).1⟩ :=
              FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne
                (by ring : 2 * (2 * S.card) = S.card * 4) _ _ _ _
                (fun h => hBC (congrArg Sigma.fst (shuffle.slotEquiv.injective h)).symm)
            rw [hcmp q, hcmp r]
            change (orderedQuarticLegEquiv _ q).1 = (orderedQuarticLegEquiv _ r).1 at hqr
            rw [hqr])
          (fun _ _ => by decide)))
    (fun B pr => by
      rw [d.componentPairEquiv_apply orders shuffle B pr]
      exact hvalue B pr.1.1 pr.1.2)


/-- The statistics-independent complex Dyson sign times vertex weight factors over connected
components. -/
theorem QuarticDiagram.dysonSign_mul_vertexWeight_eq_prod_components
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) (w : Label → ℂ) :
    (-1 : ℂ) ^ S.card * d.vertexWeight w =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((-1 : ℂ) ^ (B : Finset (Fin N)).card *
          ((d.restrictComponentConnected B.2).1).vertexWeight w) := by
  have hsign :
      (-1 : ℂ) ^ S.card =
        ∏ B : d.vertexGraph.componentPartitionOn.parts, (-1 : ℂ) ^ (B : Finset (Fin N)).card := by
    simpa using (Finpartition.pow_card_eq_prod_parts d.vertexGraph.componentPartitionOn (-1 : ℂ))
  have hweight :
      d.vertexWeight w =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          ((d.restrictComponentConnected B.2).1).vertexWeight w := by
    simpa only [QuarticDiagram.vertexWeight, QuarticDiagram.restrictComponentConnected,
      QuarticDiagram.restrictComponent_vertexLabel_equivSigmaParts, Fintype.prod_sigma] using
      (Equiv.prod_comp d.vertexGraph.componentPartitionOn.equivSigmaParts.symm
        (fun v => w (d.vertexLabel v))).symm
  rw [hsign, hweight, Finset.prod_mul_distrib]

/-- Vertex-order integration preserves multiplicativity of a component-local integrand,
including the Dyson sign and vertex weights. -/
theorem QuarticDiagram.integratedAmplitude_eq_prod_components
    (β : ℝ) (g : Label → ℂ)
    (I : ∀ {T : Finset (Fin N)}, QuarticDiagram Label N T →
      QuarticVertexOrder T → (Fin T.card → ℝ) → ℂ)
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (hshuffle : ∀ (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
        (τ : Fin S.card → ℝ),
      I d (d.assembleVertexOrder orders shuffle) τ =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          I (d.restrictComponentConnected B.2).1 (orders B) (shuffle.timeAssignment τ B))
    (hlocal : ∀ B : d.vertexGraph.componentPartitionOn.parts,
      ∀ order : QuarticVertexOrder (B : Finset (Fin N)),
        intervalIntegral.MeasurableLocallyBounded (I (d.restrictComponentConnected B.2).1 order)) :
    (-1 : ℂ) ^ S.card * d.vertexWeight g *
      (∑ order : QuarticVertexOrder S, intervalIntegral.orderedSimplexIntegral S.card β (I d order)) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((-1 : ℂ) ^ (B : Finset (Fin N)).card *
          (d.restrictComponentConnected B.2).1.vertexWeight g *
          ∑ order : QuarticVertexOrder (B : Finset (Fin N)),
            intervalIntegral.orderedSimplexIntegral (B : Finset (Fin N)).card β
              (I (d.restrictComponentConnected B.2).1 order)) := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn β
      (fun order => I d order)
      (fun B order => I (d.restrictComponentConnected B.2).1 order)
      (fun orders shuffle => funext (hshuffle orders shuffle))
      hlocal
  rw [d.dysonSign_mul_vertexWeight_eq_prod_components g, hsum, ← Finset.prod_mul_distrib]

end Common
end SecondQuantization
