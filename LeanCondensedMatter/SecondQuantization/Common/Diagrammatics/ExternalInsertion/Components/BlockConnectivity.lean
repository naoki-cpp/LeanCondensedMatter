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
  classical
  have howner (e f : Fin (2 * E)) :
      (layout.sourceEquiv e).1 = (layout.sourceEquiv f).1 ↔
        f ∈ layout.partition.part e := by
    rw [Subtype.ext_iff, layout.sourceEquiv_fst, layout.sourceEquiv_fst, eq_comm]
    exact (layout.partition.mem_part_iff_part_eq_part
      (Finset.mem_univ f) (Finset.mem_univ e)).symm
  have hpart (e : Fin (2 * E)) :
      (externalComponentPartition (layout.assembleDiagram S F).vertexGraph).part e =
        layout.partition.part e := by
    ext f
    rw [mem_externalComponentPartition_part,
      layout.assembleDiagram_reachable_iff_same_block S F hconnected]
    simpa only [layout.vertexEquiv_external] using (howner e f)
  exact Finpartition.eq_of_part_eq_on _ _ (fun e _ => hpart e)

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

/-- At full interaction support, the ordinary vertex partition retains
the entire prescribed external partition and interaction assignment. -/
theorem ExternalInsertionBlockLayout.vertexPartition_injective :
    Function.Injective (fun layout : ExternalInsertionBlockLayout E N =>
      layout.vertexPartition (Finset.univ : Finset (Fin N))) := by
  intro left right h
  have hpart : left.partition = right.partition := by
    apply Finpartition.eq_of_part_eq_on
    intro e _
    have hh := congrArg (fun p : Finpartition
        (Finset.univ : Finset (ExternalInsertionVertex E (Finset.univ : Finset (Fin N)))) =>
      (p.part (Sum.inl e)).toLeft) h
    rw [left.vertexPartition_part_toLeft, right.vertexPartition_part_toLeft,
      left.vertexEquiv_external, right.vertexEquiv_external,
      left.sourceEquiv_fst, right.sourceEquiv_fst] at hh
    exact hh
  have howner (v : Fin N) :
      (left.interactionOwner v : Finset (Fin (2 * E))) =
        (right.interactionOwner v : Finset (Fin (2 * E))) := by
    have hh := congrArg (fun p : Finpartition
        (Finset.univ : Finset (ExternalInsertionVertex E (Finset.univ : Finset (Fin N)))) =>
      (p.part (Sum.inr ⟨v, Finset.mem_univ v⟩)).toLeft) h
    rw [left.vertexPartition_part_toLeft, right.vertexPartition_part_toLeft,
      left.vertexEquiv_interaction, right.vertexEquiv_interaction] at hh
    exact hh
  cases left with
  | mk π heven owner =>
    cases right with
    | mk ρ heven' owner' =>
      dsimp at hpart
      cases hpart
      have hfunc : owner = owner' := by
        funext v
        exact Subtype.ext (howner v)
      cases hfunc
      rfl

/-- The physical connected component's external sector is exactly
the prescribed source-partition block. Together with the full-vertex
component identity, this identifies the external sector of the assembled
component without changing the fermionic source order. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_componentExternalSector_external
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    Finset.toLeft ((layout.assembleDiagram S F).vertexGraph.componentBlock
        (Sum.inl e)) =
      ((layout.sourceEquiv e).1 : Finset (Fin (2 * E))) := by
  rw [← externalComponentPartition_part_eq_toLeft_componentBlock,
    layout.externalComponentPartition_assembleDiagram S F hconnected,
    layout.sourceEquiv_fst]

/-- The interaction sector of the actual physical component containing
an external insertion is exactly the set of ambient quartic vertices
assigned to that source block. This is the interaction-side companion
to `assembleDiagram_componentExternalSector_external`; both sector
identities hold at the original vertex indices. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_componentInteractionSector_external
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    interactionSector ((layout.assembleDiagram S F).vertexGraph.componentBlock
        (Sum.inl e)) =
      layout.interactionBlock S (layout.sourceEquiv e).1 := by
  classical
  unfold ExternalInsertionBlockLayout.interactionBlock
  apply interactionSector_eq_filter
  intro v
  rw [(layout.assembleDiagram S F).vertexGraph.mem_componentBlock,
    layout.assembleDiagram_reachable_iff_same_block S F hconnected]
  rfl

/-- The legs of the *actual physical* connected component containing
an external insertion are exactly the legs assigned to its independent
source block by the global flattened-leg equivalence. This identifies
the domain of physical pairing restriction with the block's entire leg
fiber, including interaction legs and zero-interaction blocks. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_legInComponent_iff_legEquiv_fst
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E))
    (leg : Fin (2 * (2 * S.card + E))) :
    (layout.assembleDiagram S F).legInComponent
        ((layout.assembleDiagram S F).vertexGraph.componentBlock (Sum.inl e)) leg ↔
      (layout.legEquiv S leg).1 = (layout.sourceEquiv e).1 := by
  classical
  let d := layout.assembleDiagram S F
  let C : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
  change d.legInComponent C.1 leg ↔ _
  rw [d.legInComponent_iff_vertex_mem C.2 leg]
  change externalInsertionVertexOfLeg leg ∈ d.vertexGraph.componentBlock (Sum.inl e) ↔ _
  rw [d.vertexGraph.mem_componentBlock]
  rw [layout.assembleDiagram_reachable_iff_same_block S F hconnected]
  rw [layout.vertexEquiv_vertexOfLeg S leg, layout.vertexEquiv_external]

/-- The local external-pair parameter of an actual assembled graph component
is the half-cardinality of its assigned source-partition block. This closes
the dependent external-size index needed to identify physical component
restriction with the independently supplied labelled Wick block. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_componentExternalPairCount_external
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    (layout.assembleDiagram S F).externalPairCount
      ⟨(layout.assembleDiagram S F).vertexGraph.componentBlock (Sum.inl e),
        (layout.assembleDiagram S F).vertexGraph.componentBlock_mem_componentPartition
          (Sum.inl e)⟩ =
      ((layout.sourceEquiv e).1.1.card / 2) := by
  change (Finset.toLeft
    ((layout.assembleDiagram S F).vertexGraph.componentBlock (Sum.inl e))).card / 2 =
      ((layout.sourceEquiv e).1.1.card / 2)
  rw [layout.assembleDiagram_componentExternalSector_external S F hconnected e]

/-- The increasing inclusion of the actual component's legs equals the
assigned block inclusion, after identifying the local cardinalities.
The comparison does not require a separate physical pairing representation. -/
private theorem ExternalInsertionBlockLayout.componentDiagramLeg_eq_blockLeg
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    let d := layout.assembleDiagram S F
    let C : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl e),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
    let B := (layout.sourceEquiv e).1
    ∀ (h : 2 * (2 * (interactionSector C.1).card + d.externalPairCount C) =
      2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))
      (p : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C))),
      d.componentDiagramLeg C p = (layout.legEquiv S).symm ⟨B, finCongr h p⟩ := by
  classical
  intro d C B h p
  let T := ((layout.legEquiv S).subtypeEquiv
    (layout.assembleDiagram_legInComponent_iff_legEquiv_fst S F hconnected e)).trans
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

/-- The actual physical connected-component restriction and the
independently supplied block have *heterogeneously equal vertex-label
families*. Their indexing sets are equal because the assembled graph has
precisely the prescribed interaction component, not merely the same
cardinality. This is the dependent-type form needed before standardizing
the local interaction slots. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_restrictComponent_vertexLabel_heq
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    HEq (F (layout.sourceEquiv e).1).vertexLabel
      ((layout.assembleDiagram S F).restrictComponent
        ⟨(layout.assembleDiagram S F).vertexGraph.componentBlock (Sum.inl e),
          (layout.assembleDiagram S F).vertexGraph.componentBlock_mem_componentPartition
            (Sum.inl e)⟩).vertexLabel := by
  classical
  let B := (layout.sourceEquiv e).1
  let d := layout.assembleDiagram S F
  let C : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
  change HEq (F B).vertexLabel (d.restrictComponent C).vertexLabel
  refine heq_subtypeFunctions_of_finset_eq
    (F B).vertexLabel (d.restrictComponent C).vertexLabel
    (layout.assembleDiagram_componentInteractionSector_external S F hconnected e).symm ?_
  intro v
  have hidx :
      ((layout.interactionEquiv S).symm ⟨B, v⟩ : ↥S) =
        ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
    apply Subtype.ext
    rfl
  have hlabel := layout.assembleDiagram_vertexLabel S F B v
  rw [hidx] at hlabel
  exact hlabel.symm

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

/-- A pairing whose partners stay in their prescribed external blocks
also preserves the dependent sigma index after transport by the concrete
flattened-leg equivalence. -/
private theorem ExternalInsertionBlockLayout.pairingTransport_preserves_block
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hblock : ∀ leg,
      (layout.legEquiv S (d.pairing.partner leg)).1 =
        (layout.legEquiv S leg).1) :
    ∀ x, ((d.pairing.transport (layout.legEquiv S).symm).partner x).1 = x.1 := by
  intro x
  have hx := hblock ((layout.legEquiv S).symm x)
  simpa only [PairingOn.transport_partner, Equiv.symm_symm,
    Equiv.apply_symm_apply] using hx

/-- Extract a labelled local diagram from a physical pairing respecting a
prescribed independent-block layout. Local external slots and interaction
vertices retain their original ambient identities and order; the local
pairing is obtained by restricting the transported ambient involution. -/
noncomputable def ExternalInsertionBlockLayout.restrictBlock
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hblock : ∀ leg,
      (layout.legEquiv S (d.pairing.partner leg)).1 =
        (layout.legEquiv S leg).1)
    (B : layout.partition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel
      ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B) where
  externalLabel e := d.externalLabel (layout.sourceEquiv.symm ⟨B, e⟩)
  vertexLabel v := d.vertexLabel ((layout.interactionEquiv S).symm ⟨B, v⟩)
  pairing := (d.pairing.transport (layout.legEquiv S).symm).sigmaFiberPairing
    (layout.pairingTransport_preserves_block S d hblock) B

/-- Reassembly of all restricted labelled blocks recovers exactly the
original physical diagram, including every label and pairing partner. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_restrictBlock
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hblock : ∀ leg,
      (layout.legEquiv S (d.pairing.partner leg)).1 =
        (layout.legEquiv S leg).1) :
    layout.assembleDiagram S (layout.restrictBlock S d hblock) = d := by
  apply ExternalInsertionDiagram.ext
  · funext e
    exact congrArg d.externalLabel (layout.sourceEquiv.symm_apply_apply e)
  · funext v
    exact congrArg d.vertexLabel ((layout.interactionEquiv S).symm_apply_apply v)
  · change
      (PairingOn.sigmaCongrRight (fun B =>
        (d.pairing.transport (layout.legEquiv S).symm).sigmaFiberPairing
          (layout.pairingTransport_preserves_block S d hblock) B)).transport
        (layout.legEquiv S) = d.pairing
    rw [PairingOn.sigmaCongrRight_sigmaFiberPairing]
    exact (PairingOn.transportEquiv (layout.legEquiv S)).apply_symm_apply d.pairing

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

/-- The full interaction support determines its layout from the actual
graph components alone. No default external vertex is required. -/
noncomputable def ExternalInsertionDiagram.externalBlockLayout
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
      (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph) : ExternalInsertionBlockLayout E N where
  partition := externalComponentPartition d.vertexGraph
  evenBlocks := fun B =>
    d.externalComponentPartition_block_card_even B.1 B.2
  interactionOwner := fun v =>
    vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
      ⟨d.vertexGraph.componentBlock (Sum.inr ⟨v, Finset.mem_univ v⟩),
        d.vertexGraph.componentBlock_mem_componentPartition
          (Sum.inr ⟨v, Finset.mem_univ v⟩)⟩

/-- The assigned block is the actual graph component of the interaction vertex. -/
theorem ExternalInsertionDiagram.externalBlockLayout_interactionOwner
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
      (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (v : ↥(Finset.univ : Finset (Fin N))) :
    (d.externalBlockLayout hVac).interactionOwner v.1 =
      vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
        ⟨d.vertexGraph.componentBlock (Sum.inr v),
          d.vertexGraph.componentBlock_mem_componentPartition (Sum.inr v)⟩ := by
  rfl

/-- The layout's vertex coordinate is the actual graph component, reindexed
by its external support. -/
private theorem ExternalInsertionDiagram.externalBlockLayout_vertexOwner
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (v : ExternalInsertionVertex E (Finset.univ : Finset (Fin N))) :
    ((d.externalBlockLayout hVac).vertexEquiv (Finset.univ : Finset (Fin N)) v).1 =
      vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
        ⟨d.vertexGraph.componentBlock v,
          d.vertexGraph.componentBlock_mem_componentPartition v⟩ := by
  cases v with
  | inl e =>
      apply Subtype.ext
      rw [vacuumFreeComponentsEquivExternalBlocks_apply]
      exact externalComponentPartition_part_eq_toLeft_componentBlock d.vertexGraph e
  | inr w =>
      exact d.externalBlockLayout_interactionOwner hVac w

/-- The physical component layout does not split a paired propagator
between external blocks. -/
theorem ExternalInsertionDiagram.externalBlockLayout_partner_block
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (leg : Fin (2 * (2 * (Finset.univ : Finset (Fin N)).card + E))) :
    ((d.externalBlockLayout hVac).legEquiv (Finset.univ : Finset (Fin N))
      (d.pairing.partner leg)).1 =
      ((d.externalBlockLayout hVac).legEquiv (Finset.univ : Finset (Fin N)) leg).1 := by
  let S : Finset (Fin N) := Finset.univ
  let layout := d.externalBlockLayout hVac
  rw [← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S (d.pairing.partner leg)),
    ← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S leg),
    d.externalBlockLayout_vertexOwner hVac,
    d.externalBlockLayout_vertexOwner hVac]
  apply congrArg (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac)
  apply Subtype.ext
  exact (d.vertexGraph.componentBlock_eq_iff_reachable _ _).2
    (d.pairing.vertexGraph_reachable_partner (externalInsertionVertexOfLeg (E := E)) leg)

/-- Every extracted physical block is connected by the intrinsic vertex-diagram
component restriction. The local flattened coordinates merely identify its graph. -/
theorem ExternalInsertionDiagram.restrictPhysicalBlocks_preconnected
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph)
    (B : (d.externalBlockLayout hVac).partition.parts) :
    ((d.externalBlockLayout hVac).restrictBlock (Finset.univ : Finset (Fin N)) d
      (d.externalBlockLayout_partner_block hVac) B).vertexGraph.Preconnected := by
  let S : Finset (Fin N) := Finset.univ
  classical
  let layout := d.externalBlockLayout hVac
  let F := layout.restrictBlock S d (d.externalBlockLayout_partner_block hVac)
  have hRound : layout.assembleDiagram S F = d :=
    layout.assembleDiagram_restrictBlock S d (d.externalBlockLayout_partner_block hVac)
  let e := vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
  let C := e.symm B
  have howner (x : ExternalInsertionVertex E S) :
      (layout.vertexEquiv S x).1 = B ↔ x ∈ C.1 := by
    rw [d.externalBlockLayout_vertexOwner hVac x]
    calc
      _ ↔ (⟨d.vertexGraph.componentBlock x,
          d.vertexGraph.componentBlock_mem_componentPartition x⟩ :
            d.vertexGraph.componentPartition.parts) = C :=
        ⟨fun h => e.injective (h.trans (e.apply_symm_apply B).symm),
          fun h => (congrArg e h).trans (e.apply_symm_apply B)⟩
      _ ↔ _ := by
        rw [Subtype.ext_iff]
        exact d.vertexGraph.componentBlock_eq_iff_mem C.2 x
  let j : ↥C.1 ≃ ExternalInsertionVertex (B.1.card / 2) (layout.interactionBlock S B) :=
    ((layout.vertexEquiv S).subtypeEquiv (fun x => (howner x).symm)).trans
      (Equiv.sigmaSubtype B)
  let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
  have hC : C.1 ∈ D.vertexGraph.componentPartitionOn.parts := by
    rw [d.vertexDiagram_componentPartition]
    exact C.2
  let φ : (F B).vertexGraph ≃g (D.restrictComponent hC).vertexGraph :=
    { toEquiv := j.symm
      map_rel_iff' := by
        intro u v
        rw [D.restrictComponent_adj_iff hC]
        change D.vertexGraph.Adj
            (d.vertexDiagramGraphIso ((layout.vertexEquiv S).symm ⟨B, u⟩))
            (d.vertexDiagramGraphIso ((layout.vertexEquiv S).symm ⟨B, v⟩)) ↔ _
        refine d.vertexDiagramGraphIso.map_rel_iff'.trans ?_
        have hadj :
            (layout.assembleDiagram S F).vertexGraph.Adj
              ((layout.vertexEquiv S).symm ⟨B, u⟩)
              ((layout.vertexEquiv S).symm ⟨B, v⟩) ↔
            (F B).vertexGraph.Adj u v :=
          (layout.blockGraphEmbedding S F B).map_adj_iff
        rw [hRound] at hadj
        exact hadj }
  exact φ.preconnected_iff.mpr (D.restrictComponent_isConnected hC).1

/-- Extracting the actual component assignment does not change the ordinary
partition of all vertices. -/
theorem ExternalInsertionDiagram.externalBlockLayout_vertexPartition
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
      (Finset.univ : Finset (Fin N)))
    (hVac : HasNoVacuumComponent d.vertexGraph) :
    (d.externalBlockLayout hVac).vertexPartition Finset.univ =
      d.vertexGraph.componentPartition := by
  classical
  apply Finpartition.eq_of_part_eq_on
  intro v _
  ext w
  change _ ↔ w ∈ d.vertexGraph.componentBlock v
  rw [(d.externalBlockLayout hVac).mem_vertexPartition_part,
    d.externalBlockLayout_vertexOwner hVac,
    d.externalBlockLayout_vertexOwner hVac,
    d.vertexGraph.mem_componentBlock, d.vertexGraph.reachable_comm]
  constructor
  · intro h
    exact (d.vertexGraph.componentBlock_eq_iff_reachable v w).1
      (congrArg Subtype.val ((vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).injective h))
  · intro h
    apply congrArg (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac)
    exact Subtype.ext ((d.vertexGraph.componentBlock_eq_iff_reachable v w).2 h)

/-- Restriction of any external-slot family to a component of an assembly agrees
with the independently assigned block enumeration. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_componentExternalFamily_heq
    {ExternalLabel InternalLabel Value : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) (f : Fin (2 * E) → Value) :
    let d := layout.assembleDiagram S F
    let C : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl e),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
    HEq (fun i => f (d.externalSectorOrderIso C i).1)
      (fun i => f (layout.sourceEquiv.symm ⟨(layout.sourceEquiv e).1, i⟩)) := by
  classical
  let B := (layout.sourceEquiv e).1
  let d := layout.assembleDiagram S F
  let C : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
  change HEq (fun i => f (d.externalSectorOrderIso C i).1)
    (fun i => f (layout.sourceEquiv.symm ⟨B, i⟩))
  exact (Finset.restrictEvenOrder_heq_of_eq f (d.externalSector_card_even C)
    (layout.evenBlocks B)
    (layout.assembleDiagram_componentExternalSector_external S F hconnected e)).trans
    (heq_of_eq (funext fun i => congrArg f (layout.sourceEquiv_symm_apply B i).symm))

/-- Restricting an assembled diagram to a connected component recovers its original
local diagram, including the labels and pairing, up to the dependent indices. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_restrictComponent_heq_local
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (e : Fin (2 * E)) :
    let d := layout.assembleDiagram S F
    let C : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl e),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
    HEq (d.restrictComponent C) (F (layout.sourceEquiv e).1) := by
  classical
  let B := (layout.sourceEquiv e).1
  let d := layout.assembleDiagram S F
  let C : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
  let T := interactionSector (C : Finset (ExternalInsertionVertex E S))
  have hsector : T = layout.interactionBlock S B :=
    layout.assembleDiagram_componentInteractionSector_external S F hconnected e
  have hcount : d.externalPairCount C = B.1.card / 2 :=
    layout.assembleDiagram_componentExternalPairCount_external S F hconnected e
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
    rw [layout.componentDiagramLeg_eq_blockLeg S F hconnected e
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm i),
      layout.componentDiagramLeg_eq_blockLeg S F hconnected e
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm ((F B).pairing.partner i))]
    simpa only [k, Equiv.apply_symm_apply] using layout.assembleDiagram_partner S F B i
  have hpairHeq : HEq (d.restrictComponent C).pairing (F B).pairing :=
    Combinatorics.Pairing.heq_of_finCongr_transport hcards _ _ hpair
  have hsrc : HEq (d.restrictComponent C).externalLabel (F B).externalLabel := by
    exact (layout.assembleDiagram_componentExternalFamily_heq S F hconnected e
      d.externalLabel).trans (heq_of_eq (funext
        (layout.assembleDiagram_externalLabel S F B)))
  have hvertex : HEq (d.restrictComponent C).vertexLabel (F B).vertexLabel :=
    (layout.assembleDiagram_restrictComponent_vertexLabel_heq S F hconnected e).symm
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
