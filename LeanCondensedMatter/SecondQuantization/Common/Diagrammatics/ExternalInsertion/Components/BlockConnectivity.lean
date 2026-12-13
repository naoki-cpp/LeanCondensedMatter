import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockLayout
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Connectivity and restriction of assembled external-insertion blocks

Physical graph-component recovery, canonical leg and pairing restriction, and
reconstruction from block-respecting labelled diagrams.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

/-- A propagator in the assembled physical vertex graph cannot connect
different source-partition blocks, independently of whether the local graphs
are connected. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_adj_same_block
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    {v w : ExternalInsertionVertex E S}
    (h : (layout.assembleDiagram S F).vertexGraph.Adj v w) :
    (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1 :=
  PairingOn.vertexGraph_sigmaCongrRight_transport_adj_same_fiber
    (fun B => (F B).pairing) (layout.legEquiv S) (layout.vertexEquiv S)
    externalInsertionVertexOfLeg (fun _ => externalInsertionVertexOfLeg)
    (layout.vertexEquiv_vertexOfLeg S) h

/-- Each local block graph embeds as an induced graph in the assembled diagram. -/
noncomputable def ExternalInsertionBlockLayout.blockGraphEmbedding
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (B : layout.partition.parts) :
    (F B).vertexGraph ↪g (layout.assembleDiagram S F).vertexGraph :=
  PairingOn.vertexGraphSigmaCongrRightTransportEmbedding
    (fun B => (F B).pairing) (layout.legEquiv S) (layout.vertexEquiv S)
    externalInsertionVertexOfLeg (fun _ => externalInsertionVertexOfLeg)
    (layout.vertexEquiv_vertexOfLeg S) B

/-- If all independently supplied local graphs are preconnected, then
global reachability is exactly agreement of the assigned external blocks.
The forward implication holds without any connectedness assumptions. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_reachable_iff_same_block
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (v w : ExternalInsertionVertex E S) :
    (layout.assembleDiagram S F).vertexGraph.Reachable v w ↔
      (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1 := by
  exact SimpleGraph.reachable_iff_same_fiber _ (layout.vertexEquiv S)
    (fun _ _ h => layout.assembleDiagram_adj_same_block S F h)
    (fun B u v => ((hconnected B) u v).map (layout.blockGraphEmbedding S F B).toHom)
    v w

/-- The block selected by the increasing source-slot equivalence is
precisely the part of the prescribed partition containing that source. -/
@[simp]
theorem ExternalInsertionBlockLayout.sourceEquiv_fst
    (layout : ExternalInsertionBlockLayout E N) (e : Fin (2 * E)) :
    ((layout.sourceEquiv e).1 : Finset (Fin (2 * E))) =
      layout.partition.part e := by
  rfl

open Classical in
/-- The ordinary partition of all vertices prescribed by the external blocks
and their interaction fibers. The partition is independent of the labels and pairings. -/
noncomputable def ExternalInsertionBlockLayout.vertexPartition
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    Finpartition (Finset.univ : Finset (ExternalInsertionVertex E S)) :=
  Finpartition.ofSetoid {
    r := fun v w => (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  }

/-- The prescribed partition is the fiber partition of the vertex coordinates. -/
theorem ExternalInsertionBlockLayout.mem_vertexPartition_part
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v w : ExternalInsertionVertex E S) :
    w ∈ (layout.vertexPartition S).part v ↔
      (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1 := by
  classical
  unfold ExternalInsertionBlockLayout.vertexPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- The full vertex partition of a connected assembly is its prescribed
finite partition, rather than a separate recovered layout. -/
theorem ExternalInsertionBlockLayout.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (layout.assembleDiagram S F).vertexGraph.componentPartition =
      layout.vertexPartition S := by
  apply Finpartition.eq_of_part_eq_on
  intro v _
  ext w
  change w ∈ (layout.assembleDiagram S F).vertexGraph.componentBlock v ↔ _
  rw [(layout.assembleDiagram S F).vertexGraph.mem_componentBlock,
    (layout.assembleDiagram S F).vertexGraph.reachable_comm,
    layout.assembleDiagram_reachable_iff_same_block S F hconnected,
    layout.mem_vertexPartition_part]

/-- The external projection of a prescribed full vertex block is exactly
the external partition block containing the same vertex. -/
theorem ExternalInsertionBlockLayout.vertexPartition_part_toLeft
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v : ExternalInsertionVertex E S) :
    ((layout.vertexPartition S).part v).toLeft =
      ((layout.vertexEquiv S v).1 : Finset (Fin (2 * E))) := by
  classical
  ext e
  rw [Finset.mem_toLeft, layout.mem_vertexPartition_part,
    layout.vertexEquiv_external]
  change (layout.vertexEquiv S v).1 = (layout.sourceEquiv e).1 ↔ _
  rw [eq_comm, Subtype.ext_iff, layout.sourceEquiv_fst]
  exact layout.partition.part_eq_iff_mem (layout.vertexEquiv S v).1.2

/-- Independent assembly of preconnected local diagrams has exactly the
prescribed external connected-component partition. This is a statement
about actual assembled pairings, not a postulated partition of diagrams. -/
theorem ExternalInsertionBlockLayout.externalComponentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    externalComponentPartition (layout.assembleDiagram S F).vertexGraph =
      layout.partition := by
  apply Finpartition.eq_of_part_eq_on
  intro e _
  rw [externalComponentPartition_part_eq_toLeft_componentBlock]
  change ((layout.assembleDiagram S F).vertexGraph.componentPartition.part (Sum.inl e)).toLeft = _
  rw [layout.componentPartition_assembleDiagram S F hconnected,
    layout.vertexPartition_part_toLeft, layout.vertexEquiv_external, layout.sourceEquiv_fst]

/-- Membership in an actual component is determined by its external block
whenever the full graph partition agrees with the prescribed partition. -/
theorem ExternalInsertionBlockLayout.mem_component_iff_vertexOwner
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = layout.vertexPartition S)
    (C : d.vertexGraph.componentPartition.parts) (B : layout.partition.parts)
    (hB : C.1.toLeft = B.1)
    (v : ExternalInsertionVertex E S) :
    v ∈ C.1 ↔ (layout.vertexEquiv S v).1 = B := by
  obtain ⟨w, _, hw⟩ := d.vertexGraph.componentPartition.part_surjOn C.2
  have howner : (layout.vertexEquiv S w).1 = B := by
    apply Subtype.ext
    rw [← layout.vertexPartition_part_toLeft S w, ← hpart, hw]
    exact hB
  rw [← hw, hpart, layout.mem_vertexPartition_part, howner, eq_comm]

/-- The actual interaction sector is the fiber belonging to the component's
external block. This statement needs no choice of an external anchor. -/
theorem ExternalInsertionBlockLayout.componentInteractionSector_eq
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = layout.vertexPartition S)
    (C : d.vertexGraph.componentPartition.parts) (B : layout.partition.parts)
    (hB : C.1.toLeft = B.1) :
    interactionSector C.1 = layout.interactionBlock S B := by
  classical
  unfold ExternalInsertionBlockLayout.interactionBlock
  apply interactionSector_eq_filter
  intro v
  rw [layout.mem_component_iff_vertexOwner S d hpart C B hB,
    layout.vertexEquiv_interaction]
  rfl

/-- Canonical increasing leg coordinates agree on an actual component
and its prescribed block, independently of how the diagram was constructed. -/
private theorem ExternalInsertionBlockLayout.componentDiagramLeg_eq_blockLeg
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = layout.vertexPartition S)
    (C : d.vertexGraph.componentPartition.parts) (B : layout.partition.parts)
    (hB : C.1.toLeft = B.1)
    (h : 2 * (2 * (interactionSector C.1).card + d.externalPairCount C) =
      2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))
    (p : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C))) :
    d.componentDiagramLeg C p = (layout.legEquiv S).symm ⟨B, finCongr h p⟩ := by
  classical
  have hleg (i : Fin (2 * (2 * S.card + E))) :
      d.legInComponent C.1 i ↔ (layout.legEquiv S i).1 = B := by
    rw [d.legInComponent_iff_vertex_mem C.2 i,
      layout.mem_component_iff_vertexOwner S d hpart C B hB,
      layout.vertexEquiv_vertexOfLeg]
  let T := ((layout.legEquiv S).subtypeEquiv hleg).trans
    (Equiv.sigmaSubtype B)
  let c := (d.componentBlockLegEquiv C).symm.trans T
  have hbridge (i : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C))) :
      (layout.legEquiv S).symm ⟨B, c i⟩ = d.componentDiagramLeg C i := by
    change (T.symm (c i)).1 = ((d.componentBlockLegEquiv C).symm i).1
    rw [show c i = T ((d.componentBlockLegEquiv C).symm i) from rfl,
      Equiv.symm_apply_apply]
  have hc : StrictMono c := by
    intro i j hij
    apply (layout.blockLegEmbedding_strictMono S B).lt_iff_lt.mp
    rw [hbridge i, hbridge j]
    exact d.componentLegShuffle.strictMono C hij
  let iso : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C)) ≃o
      Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2)) :=
    { toEquiv := c
      map_rel_iff' := by
        intro a b
        exact hc.le_iff_le }
  have hp : c p = finCongr h p := Fin.ext (Fin.coe_orderIso_apply iso p)
  rw [← hp]
  exact (hbridge p).symm

/-- Equal finite supports allow pointwise equality of dependent subtype
functions to be promoted to heterogeneous equality of the functions. -/
private theorem heq_subtypeFunctions_of_finset_eq
    {α β : Type*} {S T : Finset α}
    (f : ↥S → β) (g : ↥T → β) (hST : S = T)
    (h : ∀ v : ↥S, f v = g ⟨v.1, hST ▸ v.2⟩) :
    HEq f g := by
  cases hST
  exact heq_of_eq (funext h)

/-- Connected local blocks also ensure that no internal-only vacuum
component survives the assembly. Each prescribed partition part is
nonempty and therefore supplies an external vertex reachable from all
its assigned interaction vertices. -/
theorem ExternalInsertionBlockLayout.hasNoVacuumComponent_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    HasNoVacuumComponent (layout.assembleDiagram S F).vertexGraph := by
  intro v
  let B : layout.partition.parts := (layout.interactionEquiv S v).1
  have hnonempty : (B : Finset (Fin (2 * E))).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (layout.partition.ne_bot B.2)
  obtain ⟨e, he⟩ := hnonempty
  refine ⟨e, ?_⟩
  apply (layout.assembleDiagram_reachable_iff_same_block S F hconnected
    (Sum.inl e) (Sum.inr v)).2
  have hsource : (layout.sourceEquiv e).1 = B := by
    apply Subtype.ext
    simpa only [layout.sourceEquiv_fst] using
      (layout.partition.part_eq_of_mem B.2 he)
  simpa only [layout.vertexEquiv_external, layout.vertexEquiv_interaction] using
    hsource

/-- Independent block assembly is **injective on the complete labelled
diagram data**: all local external labels, interaction labels and pairing
partners can be recovered from the assembled diagram.

This is the essential inverse-information statement for arbitrary external
partitions, separate from the remaining proof that connected local diagrams
produce exactly the prescribed graph component partition. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_injective
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    Function.Injective (layout.assembleDiagram (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) S) := by
  intro F G h
  funext B
  apply ExternalInsertionDiagram.ext
  · funext e
    simpa only [layout.assembleDiagram_externalLabel] using
      congrArg (fun d => d.externalLabel (layout.sourceEquiv.symm ⟨B, e⟩)) h
  · funext v
    simpa only [layout.assembleDiagram_vertexLabel] using
      congrArg (fun d => d.vertexLabel ((layout.interactionEquiv S).symm ⟨B, v⟩)) h
  · apply PairingOn.ext
    apply Equiv.ext
    intro p
    have hp := congrArg (fun d => d.pairing.partner ((layout.legEquiv S).symm ⟨B, p⟩)) h
    simp only [layout.assembleDiagram_partner] at hp
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout.legEquiv S).symm.injective hp)).2

/-- The assembled diagram has prescribed external field labels exactly
when every local block carries the induced increasing-order restriction
of those labels. No relative ordering of the numerical times is used. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_externalLabel_eq_iff
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (labels : Fin (2 * E) → ExternalLabel) :
    (layout.assembleDiagram S F).externalLabel = labels ↔
      ∀ B : layout.partition.parts,
        (F B).externalLabel =
          Finset.restrictEvenOrder labels B.1 (layout.evenBlocks B) := by
  change (layout.assembleDiagram S F).externalLabel = labels ↔
    ∀ B : layout.partition.parts, (F B).externalLabel =
      fun i => labels (layout.sourceEquiv.symm ⟨B, i⟩)
  constructor
  · intro h B
    funext i
    rw [← layout.assembleDiagram_externalLabel S F B i]
    exact congrFun h (layout.sourceEquiv.symm ⟨B, i⟩)
  · intro h
    funext e
    obtain ⟨⟨B, i⟩, rfl⟩ := layout.sourceEquiv.symm.surjective e
    rw [layout.assembleDiagram_externalLabel]
    exact congrFun (h B) i

/-- The restriction of any external-slot family agrees with the canonical
increasing order of the component's external block. -/
theorem ExternalInsertionBlockLayout.componentExternalFamily_heq
    {ExternalLabel InternalLabel Value : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (C : d.vertexGraph.componentPartition.parts) (B : layout.partition.parts)
    (hB : C.1.toLeft = B.1) (f : Fin (2 * E) → Value) :
    HEq (fun i => f (d.externalSectorOrderIso C i).1)
      (fun i => f (layout.sourceEquiv.symm ⟨B, i⟩)) :=
  (Finset.restrictEvenOrder_heq_of_eq f (d.externalSector_card_even C)
    (layout.evenBlocks B) hB).trans
    (heq_of_eq (funext fun i => congrArg f (layout.sourceEquiv_symm_apply B i).symm))

/-- The actual restriction of an assembled diagram recovers the local diagram
on its component's external block, without choosing a distinguished vertex. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_restrictComponent_heq_local
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (C : (layout.assembleDiagram S F).vertexGraph.componentPartition.parts)
    (B : layout.partition.parts) (hB : C.1.toLeft = B.1) :
    HEq ((layout.assembleDiagram S F).restrictComponent C) (F B) := by
  classical
  let d := layout.assembleDiagram S F
  let T := interactionSector (C : Finset (ExternalInsertionVertex E S))
  have hpart := layout.componentPartition_assembleDiagram S F hconnected
  have hsector : T = layout.interactionBlock S B :=
    layout.componentInteractionSector_eq S d hpart C B hB
  have hcount : d.externalPairCount C = B.1.card / 2 :=
    congrArg (fun t : Finset (Fin (2 * E)) => t.card / 2) hB
  have hcards : 2 * T.card + d.externalPairCount C =
      2 * (layout.interactionBlock S B).card + B.1.card / 2 := by
    rw [hsector, hcount]
  have hpair :
      (d.restrictComponent C).pairing.transport
        (finCongr (congrArg (fun k : ℕ => 2 * k) hcards)).symm =
      (F B).pairing := by
    let k : Fin (2 * (2 * T.card + d.externalPairCount C)) ≃
        Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2)) :=
      finCongr (congrArg (fun k : ℕ => 2 * k) hcards)
    change (d.pairing.restrictAlongEquiv (d.legInComponent C.1)
      (d.legInComponent_partner_iff C.1) (d.componentBlockLegEquiv C)).transport k.symm =
        (F B).pairing
    rw [PairingOn.restrictAlongEquiv, PairingOn.transport_trans]
    change d.pairing.restrictAlongEquiv (d.legInComponent C.1)
      (d.legInComponent_partner_iff C.1) ((d.componentBlockLegEquiv C).trans k) =
        (F B).pairing
    refine d.pairing.restrictAlongEquiv_eq _ _ _ _ ?_
    intro i
    change d.pairing.partner (d.componentDiagramLeg C (k.symm i)) =
      d.componentDiagramLeg C (k.symm ((F B).pairing.partner i))
    rw [layout.componentDiagramLeg_eq_blockLeg S d hpart C B hB
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm i),
      layout.componentDiagramLeg_eq_blockLeg S d hpart C B hB
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm ((F B).pairing.partner i))]
    simpa only [k, Equiv.apply_symm_apply] using layout.assembleDiagram_partner S F B i
  have hpairHeq : HEq (d.restrictComponent C).pairing (F B).pairing :=
    Combinatorics.Pairing.heq_of_finCongr_transport hcards _ _ hpair
  have hsrc : HEq (d.restrictComponent C).externalLabel (F B).externalLabel := by
    exact (layout.componentExternalFamily_heq S d C B hB
      d.externalLabel).trans (heq_of_eq (funext
        (layout.assembleDiagram_externalLabel S F B)))
  have hvertex : HEq (d.restrictComponent C).vertexLabel (F B).vertexLabel := by
    apply HEq.symm
    refine heq_subtypeFunctions_of_finset_eq
      (F B).vertexLabel (d.restrictComponent C).vertexLabel hsector.symm ?_
    intro v
    have hidx :
        ((layout.interactionEquiv S).symm ⟨B, v⟩ : ↥S) =
          ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
      apply Subtype.ext
      rfl
    have hlabel := layout.assembleDiagram_vertexLabel S F B v
    rw [hidx] at hlabel
    exact hlabel.symm
  exact ExternalInsertionDiagram.heq_of_fields hcount hsector
    (d.restrictComponent C) (F B) hsrc hvertex hpairHeq

/-- Canonical increasing interaction-slot standardization respects
heterogeneous equality of diagrams with equal external-pair counts and interaction supports. -/
theorem ExternalInsertionDiagram.standardSlotCongr_heq
    {ExternalLabel InternalLabel : Type*} {E₁ E₂ n : ℕ}
    {S₁ S₂ : Finset (Fin n)}
    (hE : E₁ = E₂) (hS : S₁ = S₂)
    (p : ExternalInsertionDiagram ExternalLabel InternalLabel E₁ n S₁)
    (q : ExternalInsertionDiagram ExternalLabel InternalLabel E₂ n S₂)
    (hp : HEq p q) :
    HEq (p.slotCongr (Combinatorics.standardSlotEquiv S₁))
      (q.slotCongr (Combinatorics.standardSlotEquiv S₂)) := by
  cases hE
  cases hS
  exact heq_of_eq (congrArg
    (fun d : ExternalInsertionDiagram ExternalLabel InternalLabel E₁ n S₁ =>
      d.slotCongr (Combinatorics.standardSlotEquiv S₁)) (eq_of_heq hp))


end Common
end SecondQuantization
