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
      orderedQuarticLegEquiv (B : Finset (Fin N)).card).trans
    (((Equiv.sigmaProdDistrib
        (fun B : d.vertexGraph.componentPartitionOn.parts => Fin (B : Finset (Fin N)).card)
        (Fin 4)).symm).trans
      ((Equiv.prodCongr shuffle.slotEquiv (Equiv.refl (Fin 4))).trans
        (orderedQuarticLegEquiv S.card).symm))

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
  simp [QuarticDiagram.componentOrderedLeg, QuarticDiagram.componentOrderedLegEquiv]

/-- The component ordered-leg embedding preserves the flattened-leg order. -/
theorem QuarticDiagram.componentOrderedLeg_strictMono {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) :
    StrictMono (d.componentOrderedLeg shuffle B) :=
  FiniteIndex.blockMap_strictMono
    (by ring : 2 * (2 * (B : Finset (Fin N)).card) = (B : Finset (Fin N)).card * 4)
    (by ring : 2 * (2 * S.card) = S.card * 4)
    (fun i => shuffle.slotEquiv ⟨B, i⟩) (shuffle.strictMono B)

/-- The assembled global order sends a component slot to the same underlying labelled vertex as its
component-local order. -/
theorem QuarticDiagram.assembleVertexOrder_componentSlot_val
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) (i : Fin (B : Finset (Fin N)).card) :
    ((d.assembleVertexOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩) : ↥S) : Fin N) =
      ((orders B i : ↥(B : Finset (Fin N))) : Fin N) := by
  let π := d.vertexGraph.componentPartitionOn
  have hslot :
      (π.assembleOrder orders shuffle).symm (π.partEquiv orders ⟨B, i⟩) =
        shuffle.slotEquiv ⟨B, i⟩ :=
    Combinatorics.assembleFamilyOrderOfSize_symm_apply
      (F := fun C : π.parts => ↥(C : Finset (Fin N)))
      (size := fun C : π.parts => (C : Finset (Fin N)).card)
      π.equivSigmaParts orders shuffle B i
  change (π.assembleOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩)).1 = _
  simp [← hslot, Finpartition.partEquiv, Finpartition.equivSigmaParts]

/-- Vertex labels agree between the assembled global diagram and a restricted component. -/
theorem QuarticDiagram.restrictComponent_vertexLabel_componentOrder
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts) (i : Fin (B : Finset (Fin N)).card) :
    (d.restrictComponent B.2).vertexLabel (orders B i) =
      d.vertexLabel (d.assembleVertexOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩)) := by
  unfold QuarticDiagram.restrictComponent
  apply congrArg d.vertexLabel
  apply Subtype.ext
  simpa using (d.assembleVertexOrder_componentSlot_val orders shuffle B i).symm

@[simp]
theorem vertexOfLeg_orderedLegToDiagramLeg (S : Finset (Fin N))
    (order : QuarticVertexOrder S) (p : Fin (2 * (2 * S.card))) :
    vertexOfLeg (orderedLegToDiagramLeg S order p) =
      order (orderedQuarticLegEquiv S.card p).1 := by
  change ((quarticLegEquiv S) ((orderedLegToDiagramLeg S order) p)).1 = _
  simp [orderedLegToDiagramLeg]

@[simp]
theorem localLegOfLeg_orderedLegToDiagramLeg (S : Finset (Fin N))
    (order : QuarticVertexOrder S) (p : Fin (2 * (2 * S.card))) :
    localLegOfLeg (orderedLegToDiagramLeg S order p) =
      (orderedQuarticLegEquiv S.card p).2 := by
  change ((quarticLegEquiv S) ((orderedLegToDiagramLeg S order) p)).2 = _
  simp [orderedLegToDiagramLeg]

/-- Passing a component-local ordered leg to the ambient fixed diagram-leg coordinates agrees with
first embedding it into the assembled global ordered-leg enumeration. -/
theorem QuarticDiagram.orderedLegToDiagramLeg_componentOrderedLeg
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.ComponentVertexOrders) (shuffle : d.ComponentShuffle)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    orderedLegToDiagramLeg S (d.assembleVertexOrder orders shuffle)
        (d.componentOrderedLeg shuffle B p) =
      d.componentDiagramLeg B
        (orderedLegToDiagramLeg (B : Finset (Fin N)) (orders B) p) := by
  apply (quarticLegEquiv S).injective
  apply Prod.ext
  · change vertexOfLeg
      (orderedLegToDiagramLeg S (d.assembleVertexOrder orders shuffle)
        (d.componentOrderedLeg shuffle B p)) =
      vertexOfLeg
        (d.componentDiagramLeg B
          (orderedLegToDiagramLeg (B : Finset (Fin N)) (orders B) p))
    apply Subtype.ext
    simp only [vertexOfLeg_orderedLegToDiagramLeg,
      d.orderedQuarticLegEquiv_componentOrderedLeg]
    rw [d.vertexOfLeg_componentDiagramLeg_val, vertexOfLeg_orderedLegToDiagramLeg]
    exact d.assembleVertexOrder_componentSlot_val orders shuffle B _
  · change localLegOfLeg
      (orderedLegToDiagramLeg S (d.assembleVertexOrder orders shuffle)
        (d.componentOrderedLeg shuffle B p)) =
      localLegOfLeg
        (d.componentDiagramLeg B
          (orderedLegToDiagramLeg (B : Finset (Fin N)) (orders B) p))
    simp [d.localLegOfLeg_componentDiagramLeg]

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
  apply (orderedLegToDiagramLeg S (d.assembleVertexOrder orders shuffle)).injective
  simp only [QuarticDiagram.pairingInOrder,
    Combinatorics.PairingOn.transport_partner, Equiv.apply_symm_apply]
  rw [d.orderedLegToDiagramLeg_componentOrderedLeg orders shuffle B,
    d.orderedLegToDiagramLeg_componentOrderedLeg orders shuffle B, Equiv.apply_symm_apply]
  exact (d.componentDiagramLeg_restrictComponent_partner B
    (orderedLegToDiagramLeg (B : Finset (Fin N)) (orders B) p)).symm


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
