import LeanCondensedMatter.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Pairing.ComponentPairEquiv
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight

set_option linter.style.header false

/-!
# Component factorization of quartic crossing parity

The crossing count of an assembled global pairing is the double sum of oriented crossing counts over
connected components. Two pairs taken from distinct components have disjoint endpoints, so their
crossing parity is the parity of the four endpoint comparisons. Reindexing those comparisons by the
flattened legs of the two components makes each vertex contribute a whole four-leg block, hence a
multiple of four. The off-diagonal contributions therefore cancel modulo two, leaving the
component-local crossing counts and with them the factorization of the pairing weight over
connected components.

This layer is label-, statistics-realization-, and state-independent. The final weight theorem is
parameterized only by `Statistics`.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- For distinct components, comparison of assembled legs is exactly comparison of their global
vertex slots. -/
private theorem QuarticDiagram.componentOrderedLeg_lt_iff_slot_lt
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) (shuffle : d.ComponentShuffle)
    (B C : d.vertexGraph.componentPartitionOn.parts) (hBC : B ≠ C)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card)))
    (q : Fin (2 * (2 * (C : Finset (Fin N)).card))) :
    d.componentOrderedLeg shuffle B p < d.componentOrderedLeg shuffle C q ↔
      shuffle.slotEquiv
          ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩ <
        shuffle.slotEquiv
          ⟨C, (orderedQuarticLegEquiv (C : Finset (Fin N)).card q).1⟩ := by
  have hslot_ne :
      shuffle.slotEquiv
          ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩ ≠
        shuffle.slotEquiv
          ⟨C, (orderedQuarticLegEquiv (C : Finset (Fin N)).card q).1⟩ := by
    intro hslot
    have hsigma := shuffle.slotEquiv.injective hslot
    exact hBC (congrArg Sigma.fst hsigma)
  unfold QuarticDiagram.componentOrderedLeg
  exact FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne
    (by ring : 2 * (2 * S.card) = S.card * 4)
    (shuffle.slotEquiv
      ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩)
    (shuffle.slotEquiv
      ⟨C, (orderedQuarticLegEquiv (C : Finset (Fin N)).card q).1⟩)
    (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).2
    (orderedQuarticLegEquiv (C : Finset (Fin N)).card q).2 hslot_ne

/-- Distinct components have an even number of geometric crossings because each
interaction vertex contributes a complete four-leg block. -/
private theorem QuarticDiagram.componentGeometricCrossingCount_mod_two_eq_zero
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B C : d.vertexGraph.componentPartitionOn.parts) (hBC : B ≠ C) :
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).componentGeometricCrossingCount
        (d.componentPairEquiv orders shuffle) B C % 2 = 0 := by
  classical
  let fiber := (orderedQuarticLegEquiv (C : Finset (Fin N)).card).trans
    (Equiv.sigmaEquivProd (Fin (C : Finset (Fin N)).card) (Fin 4)).symm
  exact Combinatorics.PairingOn.componentGeometricCrossingCount_mod_two_eq_zero_of_even_fiber
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
    (d.componentPairEquiv orders shuffle)
    (fun D => ((d.restrictComponent D.2).pairingInOrder (orders D)).pairEndpointEquiv)
    (fun D p => d.componentOrderedLeg shuffle D p)
    (fun D p => Or.inl (by
      apply Prod.ext <;>
        simp [Combinatorics.PairingOn.pairEndpointEquiv_apply,
          Combinatorics.pairEndpointAt,
          d.componentPairEquiv_apply]))
    B C hBC
    fiber
    (fun p q r hqr => by
      rw [d.componentOrderedLeg_lt_iff_slot_lt shuffle C B (Ne.symm hBC) q p,
        d.componentOrderedLeg_lt_iff_slot_lt shuffle C B (Ne.symm hBC) r p]
      change (orderedQuarticLegEquiv (C : Finset (Fin N)).card q).1 =
        (orderedQuarticLegEquiv (C : Finset (Fin N)).card r).1 at hqr
      rw [hqr])
    (fun _ => by decide)

/-- The assembled global crossing count has the same parity as the sum of component-local crossing
counts. -/
theorem QuarticDiagram.pairingInOrder_crossingCount_mod_two_eq_sum_components
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle) :
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).crossingCount % 2 =
      (∑ B : d.vertexGraph.componentPartitionOn.parts,
        ((d.restrictComponent B.2).pairingInOrder (orders B)).crossingCount) % 2 := by
  rw [Combinatorics.PairingOn.crossingCount_mod_two_eq_sum_componentCrossingCount_of_geometric_even
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
    (d.componentPairEquiv orders shuffle)
    (fun B C hBC =>
      d.componentGeometricCrossingCount_mod_two_eq_zero orders shuffle B C hBC)]
  apply congrArg (fun n : ℕ => n % 2)
  apply Finset.sum_congr rfl
  intro B _
  exact Combinatorics.PairingOn.componentCrossingCount_self_eq
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
    ((d.restrictComponent B.2).pairingInOrder (orders B))
    (d.componentPairEquiv orders shuffle) B
    (Equiv.refl (d.LocalOrderedPair orders B))
    (d.componentOrderedLeg shuffle B)
    (d.componentOrderedLeg_strictMono shuffle B)
    (fun pr => by
      simpa using d.componentPairEquiv_apply orders shuffle B pr)

/-- Pairing weight factors over connected components for every component shuffle. -/
theorem QuarticDiagram.pairingInOrder_weight_eq_prod_components
    (s : Statistics) {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle) :
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).weight s =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((d.restrictComponent B.2).pairingInOrder (orders B)).weight s := by
  simpa only [Pairing.weight] using
    BlochDeDominicis.zetaInt_pow_eq_prod_of_sum_mod_two_eq s
      (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).crossingCount
      (fun B : d.vertexGraph.componentPartitionOn.parts =>
        ((d.restrictComponent B.2).pairingInOrder (orders B)).crossingCount)
      (d.pairingInOrder_crossingCount_mod_two_eq_sum_components orders shuffle)

end Common
end SecondQuantization
