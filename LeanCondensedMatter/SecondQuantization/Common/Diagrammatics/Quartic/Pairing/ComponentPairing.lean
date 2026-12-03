import LeanCondensedMatter.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Combinatorics.PerfectPairing.ComponentDecomposition
import LeanCondensedMatter.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Components.ComponentRestriction

set_option linter.style.header false

/-!
# Component-local quartic pairing compatibility

This module contains the statistics-independent ordered-leg embedding and pairing compatibility used
when a quartic diagram is decomposed into connected components.  A component-local ordered leg is
embedded into an assembled global vertex order, and the transported global pairing is shown to agree
with the pairing of the restricted component. The same leg equivalence also assembles all
component-local normalized pairs into the global normalized-pair type.

The results depend only on `Common.QuarticDiagram`; no fermionic or bosonic operator realization is
used.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-! ## Component-local vertex orders and their global assembly -/

/-- A vertex order on every connected-component block of `d`. -/
abbrev QuarticDiagram.ComponentVertexOrders {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) :=
  d.vertexGraph.componentPartitionOn.PartOrders

/-- An order-preserving interleaving of all component-local slots into the ambient global slots. -/
abbrev QuarticDiagram.ComponentShuffle {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) :=
  d.vertexGraph.componentPartitionOn.PartShuffle

/-- Assemble a global vertex order from component-local orders and an order-preserving shuffle. -/
noncomputable def QuarticDiagram.assembleVertexOrder {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (orders : d.ComponentVertexOrders)
    (shuffle : d.ComponentShuffle) : QuarticVertexOrder S :=
  d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle

/-! ## Component-local pairing compatibility -/

/-- The normalized ordered pairs of one restricted component. -/
abbrev QuarticDiagram.LocalOrderedPair {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (orders : d.ComponentVertexOrders)
    (B : d.vertexGraph.componentPartitionOn.parts) :=
  ((d.restrictComponent B.2).pairingInOrder (orders B)).NormalizedPair

/-- All component-local ordered legs, assembled by a component shuffle, are equivalent to the global
ordered-leg enumeration. -/
private noncomputable def QuarticDiagram.componentOrderedLegEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (shuffle : d.ComponentShuffle) :
    (Σ B : d.vertexGraph.componentPartitionOn.parts,
      Fin (2 * (2 * (B : Finset (Fin N)).card))) ≃ Fin (2 * (2 * S.card)) :=
  (Equiv.sigmaCongrRight fun B : d.vertexGraph.componentPartitionOn.parts =>
    (orderedQuarticLegEquiv (B : Finset (Fin N)).card).trans
      ((Equiv.sigmaEquivProd _ (Fin 4)).symm.trans toLex)).trans
    ((shuffle.legEquiv (K := fun _ => Fin 4) (fun _ _ => Equiv.refl (Fin 4))).trans
      (ofLex.trans ((Equiv.sigmaEquivProd _ (Fin 4)).trans
        (orderedQuarticLegEquiv S.card).symm)))

/-- Embed a component-local ordered flattened leg into the assembled global ordered-leg
enumeration. -/
noncomputable def QuarticDiagram.componentOrderedLeg {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    Fin (2 * (2 * (B : Finset (Fin N)).card)) → Fin (2 * (2 * S.card)) :=
  fun p => d.componentOrderedLegEquiv shuffle ⟨B, p⟩

@[simp]
theorem QuarticDiagram.orderedQuarticLegEquiv_componentOrderedLeg
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (shuffle : d.ComponentShuffle) (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    orderedQuarticLegEquiv S.card (d.componentOrderedLeg shuffle B p) =
      (shuffle.slotEquiv ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩,
        (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).2) := by
  change orderedQuarticLegEquiv S.card ((orderedQuarticLegEquiv S.card).symm
    (shuffle.slotEquiv ⟨B, (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).1⟩,
      (orderedQuarticLegEquiv (B : Finset (Fin N)).card p).2)) = _
  exact Equiv.apply_symm_apply _ _

/-- The component ordered-leg embedding preserves the flattened-leg order. -/
theorem QuarticDiagram.componentOrderedLeg_strictMono {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    StrictMono (d.componentOrderedLeg shuffle B) :=
  FiniteIndex.blockMap_strictMono
    (by ring : 2 * (2 * (B : Finset (Fin N)).card) = (B : Finset (Fin N)).card * 4)
    (by ring : 2 * (2 * S.card) = S.card * 4)
    (fun i => shuffle.slotEquiv ⟨B, i⟩) (shuffle.strictMono B)

/-- Vertex labels agree between the assembled global diagram and a restricted component. -/
theorem QuarticDiagram.restrictComponent_vertexLabel_componentOrder
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) (i : Fin (B : Finset (Fin N)).card) :
    (d.restrictComponent B.2).vertexLabel (orders B i) =
      d.vertexLabel (d.assembleVertexOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩)) := by
  rw [d.restrictComponent_vertexLabel_equivSigmaParts]
  exact congrArg d.vertexLabel
    (Finpartition.assembleOrder_apply_slot _ orders shuffle B i).symm

/-- The assembled global ordered pairing partner is the component ordered-leg embedding of the
component-local ordered pairing partner. -/
theorem QuarticDiagram.pairingInOrder_partner_componentOrderedLeg
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).partner
        (d.componentOrderedLeg shuffle B p) =
      d.componentOrderedLeg shuffle B
        (((d.restrictComponent B.2).pairingInOrder (orders B)).partner p) := by
  let D := quarticDiagramEquivVertexDiagram S d
  have hB : (B : Finset (Fin N)) ∈ D.vertexGraph.componentPartitionOn.parts := by
    simpa only [D, quarticDiagramEquivVertexDiagram_vertexGraph] using B.2
  let eG := VertexDiagram.orderedLegEquiv (Leg := fun _ : Label => Fin 4)
    D.vertexLabel (d.assembleVertexOrder orders shuffle)
  let R := D.restrictComponent hB
  let eL := VertexDiagram.orderedLegEquiv (Leg := fun _ : Label => Fin 4)
    R.vertexLabel (orders B)
  let fG := (orderedQuarticLegEquiv S.card).trans
    ((Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm.trans toLex)
  let fL := (orderedQuarticLegEquiv (B : Finset (Fin N)).card).trans
    ((Equiv.sigmaEquivProd (Fin (B : Finset (Fin N)).card) (Fin 4)).symm.trans toLex)
  have hg : d.pairingInOrder (d.assembleVertexOrder orders shuffle) =
      (D.pairing.transport eG).transport fG :=
    d.pairingInOrder_eq_transport_orderedDataEquiv _
  have hl : (d.restrictComponent B.2).pairingInOrder (orders B) =
      (R.pairing.transport eL).transport fL := by
    rw [QuarticDiagram.pairingInOrder_eq_transport_orderedDataEquiv,
      quarticDiagramEquivVertexDiagram_restrictComponent d B.2 hB] <;> rfl
  have hcoord (q : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
      eG (fG (d.componentOrderedLeg shuffle B q)) =
        D.includeLeg (D.vertexGraph.componentPartitionOn.le hB) (eL (fL q)) := by
    apply Sigma.ext
    · change d.assembleVertexOrder orders shuffle
          (orderedQuarticLegEquiv S.card (d.componentOrderedLeg shuffle B q)).1 =
        ⟨(orders B (orderedQuarticLegEquiv (B : Finset (Fin N)).card q).1).1, _⟩
      rw [d.orderedQuarticLegEquiv_componentOrderedLeg]
      exact Finpartition.assembleOrder_apply_slot _ orders shuffle B _
    · change HEq (orderedQuarticLegEquiv S.card (d.componentOrderedLeg shuffle B q)).2
        (orderedQuarticLegEquiv (B : Finset (Fin N)).card q).2
      rw [d.orderedQuarticLegEquiv_componentOrderedLeg]
  rw [hg, hl, PairingOn.transport_trans, PairingOn.transport_trans]
  apply (fG.trans eG).injective
  simp only [PairingOn.transport_partner, Equiv.apply_symm_apply, Equiv.trans_apply]
  rw [hcoord, hcoord]
  change D.pairing.partner
      (D.includeLeg (D.vertexGraph.componentPartitionOn.le hB) (eL (fL p))) =
    D.includeLeg (D.vertexGraph.componentPartitionOn.le hB)
      ((fL.trans eL) ((fL.trans eL).symm (R.pairing.partner (eL (fL p)))))
  rw [Equiv.apply_symm_apply]
  exact D.restrictComponent_partner hB (eL (fL p))

/-- Component-local normalized pairs are equivalent to the normalized pairs of the assembled global
pairing. -/
noncomputable def QuarticDiagram.componentPairEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (orders : d.ComponentVertexOrders)
    (shuffle : d.ComponentShuffle) :
    (Σ B : d.vertexGraph.componentPartitionOn.parts, d.LocalOrderedPair orders B) ≃
      (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).NormalizedPair :=
  (d.pairingInOrder (d.assembleVertexOrder orders shuffle)).normalizedPairSigmaEquiv
    (fun B => (d.restrictComponent B.2).pairingInOrder (orders B))
    (d.componentOrderedLegEquiv shuffle)
    (d.pairingInOrder_partner_componentOrderedLeg orders shuffle)

@[simp]
theorem QuarticDiagram.componentPairEquiv_apply {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (orders : d.ComponentVertexOrders)
    (shuffle : d.ComponentShuffle) (B : d.vertexGraph.componentPartitionOn.parts)
    (pr : d.LocalOrderedPair orders B) :
    (d.componentPairEquiv orders shuffle ⟨B, pr⟩).1 =
      (d.componentOrderedLeg shuffle B pr.1.1,
        d.componentOrderedLeg shuffle B pr.1.2) := by
  exact PairingOn.normalizedPairSigmaEquiv_apply_of_strictMono
    (d.pairingInOrder (d.assembleVertexOrder orders shuffle))
    (fun C => (d.restrictComponent C.2).pairingInOrder (orders C))
    (d.componentOrderedLegEquiv shuffle)
    (d.pairingInOrder_partner_componentOrderedLeg orders shuffle)
    (fun C => d.componentOrderedLeg_strictMono shuffle C) B pr

end Common
end SecondQuantization
