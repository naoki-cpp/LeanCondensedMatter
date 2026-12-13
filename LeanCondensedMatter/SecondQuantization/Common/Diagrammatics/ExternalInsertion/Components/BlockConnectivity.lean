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

/-- Independent assembly of preconnected local diagrams has exactly the
prescribed external connected-component partition. This is a statement
about actual assembled pairings, not a postulated partition of diagrams. -/
theorem ExternalInsertion.externalComponentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    externalComponentPartition ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph =
      π := by
  apply Finpartition.eq_of_part_eq_on
  intro e _
  rw [externalComponentPartition_part_eq_toLeft_componentBlock]
  change (((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph.componentPartition.part (Sum.inl e)).toLeft = _
  rw [(ExternalInsertion.componentPartition_assembleDiagram π heven σ) S F hconnected,
    (ExternalInsertion.vertexPartition_part_toLeft π heven σ), (ExternalInsertion.vertexEquiv_external π heven σ), (ExternalInsertion.sourceEquiv_fst π heven)]

/-- Membership in an actual component is determined by its external block
whenever the full graph partition agrees with the prescribed partition. -/
theorem ExternalInsertion.mem_component_iff_vertexOwner
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1)
    (v : ExternalInsertionVertex E S) :
    v ∈ C.1 ↔ ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = B := by
  obtain ⟨w, _, hw⟩ := d.vertexGraph.componentPartition.part_surjOn C.2
  have howner : ((ExternalInsertion.vertexEquiv π heven σ) S w).1 = B := by
    apply Subtype.ext
    rw [← (ExternalInsertion.vertexPartition_part_toLeft π heven σ) S w, ← hpart, hw]
    exact hB
  rw [← hw, hpart, (ExternalInsertion.mem_vertexPartition_part π heven σ), howner, eq_comm]

/-- The actual interaction sector is the fiber belonging to the component's
external block. This statement needs no choice of an external anchor. -/
theorem ExternalInsertion.componentInteractionSector_eq
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1) :
    interactionSector C.1 = (ExternalInsertion.interactionBlock σ) S B := by
  classical
  unfold ExternalInsertion.interactionBlock
  apply interactionSector_eq_filter
  intro v
  rw [(ExternalInsertion.mem_component_iff_vertexOwner π heven σ) S d hpart C B hB,
    (ExternalInsertion.vertexEquiv_interaction π heven σ)]
  rfl

/-- Canonical increasing leg coordinates agree on an actual component
and its prescribed block, independently of how the diagram was constructed. -/
private theorem ExternalInsertion.componentDiagramLeg_eq_blockLeg
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1)
    (h : 2 * (2 * (interactionSector C.1).card + d.externalPairCount C) =
      2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))
    (p : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C))) :
    d.componentDiagramLeg C p = ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, finCongr h p⟩ := by
  classical
  have hleg (i : Fin (2 * (2 * S.card + E))) :
      d.legInComponent C.1 i ↔ ((ExternalInsertion.legEquiv π heven σ) S i).1 = B := by
    rw [d.legInComponent_iff_vertex_mem C.2 i,
      (ExternalInsertion.mem_component_iff_vertexOwner π heven σ) S d hpart C B hB,
      (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ)]
  let T := (((ExternalInsertion.legEquiv π heven σ) S).subtypeEquiv hleg).trans
    (Equiv.sigmaSubtype B)
  let c := (d.componentBlockLegEquiv C).symm.trans T
  have hbridge (i : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C))) :
      ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, c i⟩ = d.componentDiagramLeg C i := by
    change (T.symm (c i)).1 = ((d.componentBlockLegEquiv C).symm i).1
    rw [show c i = T ((d.componentBlockLegEquiv C).symm i) from rfl,
      Equiv.symm_apply_apply]
  have hc : StrictMono c := by
    intro i j hij
    apply ((ExternalInsertion.blockLegEmbedding_strictMono π heven σ) S B).lt_iff_lt.mp
    rw [hbridge i, hbridge j]
    exact d.componentLegShuffle.strictMono C hij
  let iso : Fin (2 * (2 * (interactionSector C.1).card + d.externalPairCount C)) ≃o
      Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2)) :=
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
theorem ExternalInsertion.hasNoVacuumComponent_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    HasNoVacuumComponent ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph := by
  intro v
  let B : π.parts := ((ExternalInsertion.interactionEquiv σ) S v).1
  have hnonempty : (B : Finset (Fin (2 * E))).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (π.ne_bot B.2)
  obtain ⟨e, he⟩ := hnonempty
  refine ⟨e, ?_⟩
  rw [← ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph.mem_componentBlock]
  change Sum.inl e ∈ ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph.componentPartition.part (Sum.inr v)
  rw [(ExternalInsertion.componentPartition_assembleDiagram π heven σ) S F hconnected,
    (ExternalInsertion.mem_vertexPartition_part π heven σ), eq_comm]
  have hsource : ((ExternalInsertion.sourceEquiv π heven) e).1 = B := by
    apply Subtype.ext
    simpa only [(ExternalInsertion.sourceEquiv_fst π heven)] using
      (π.part_eq_of_mem B.2 he)
  simpa only [(ExternalInsertion.vertexEquiv_external π heven σ), (ExternalInsertion.vertexEquiv_interaction π heven σ)] using
    hsource

/-- Independent block assembly is **injective on the complete labelled
diagram data**: all local external labels, interaction labels and pairing
partners can be recovered from the assembled diagram.

This is the essential inverse-information statement for arbitrary external
partitions, separate from the remaining proof that connected local diagrams
produce exactly the prescribed graph component partition. -/
theorem ExternalInsertion.assembleDiagram_injective
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    Function.Injective ((ExternalInsertion.assembleDiagram π heven σ) (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) S) := by
  intro F G h
  funext B
  apply ExternalInsertionDiagram.ext
  · funext e
    simpa only [(ExternalInsertion.assembleDiagram_externalLabel π heven σ)] using
      congrArg (fun d => d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, e⟩)) h
  · funext v
    simpa only [(ExternalInsertion.assembleDiagram_vertexLabel π heven σ)] using
      congrArg (fun d => d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)) h
  · apply PairingOn.ext
    apply Equiv.ext
    intro p
    have hp := congrArg (fun d => d.pairing.partner (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩)) h
    simp only [(ExternalInsertion.assembleDiagram_partner π heven σ)] at hp
    exact eq_of_heq (Sigma.mk.inj_iff.mp (((ExternalInsertion.legEquiv π heven σ) S).symm.injective hp)).2

/-- The assembled diagram has prescribed external field labels exactly
when every local block carries the induced increasing-order restriction
of those labels. No relative ordering of the numerical times is used. -/
theorem ExternalInsertion.assembleDiagram_externalLabel_eq_iff
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (labels : Fin (2 * E) → ExternalLabel) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel = labels ↔
      ∀ B : π.parts,
        (F B).externalLabel =
          Finset.restrictEvenOrder labels B.1 (heven B) := by
  change ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel = labels ↔
    ∀ B : π.parts, (F B).externalLabel =
      fun i => labels ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
  constructor
  · intro h B
    funext i
    rw [← (ExternalInsertion.assembleDiagram_externalLabel π heven σ) S F B i]
    exact congrFun h ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
  · intro h
    funext e
    obtain ⟨⟨B, i⟩, rfl⟩ := (ExternalInsertion.sourceEquiv π heven).symm.surjective e
    rw [(ExternalInsertion.assembleDiagram_externalLabel π heven σ)]
    exact congrFun (h B) i

/-- The restriction of any external-slot family agrees with the canonical
increasing order of the component's external block. -/
theorem ExternalInsertion.componentExternalFamily_heq
    {ExternalLabel InternalLabel Value : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1) (f : Fin (2 * E) → Value) :
    HEq (fun i => f (d.externalSectorOrderIso C i).1)
      (fun i => f ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)) :=
  (Finset.restrictEvenOrder_heq_of_eq f (d.externalSector_card_even C)
    (heven B) hB).trans
    (heq_of_eq (funext fun i => congrArg f ((ExternalInsertion.sourceEquiv_symm_apply π heven) B i).symm))

/-- The actual restriction of an assembled diagram recovers the local diagram
on its component's external block, without choosing a distinguished vertex. -/
theorem ExternalInsertion.assembleDiagram_restrictComponent_heq_local
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (C : ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph.componentPartition.parts)
    (B : π.parts) (hB : C.1.toLeft = B.1) :
    HEq (((ExternalInsertion.assembleDiagram π heven σ) S F).restrictComponent C) (F B) := by
  classical
  let d := (ExternalInsertion.assembleDiagram π heven σ) S F
  let T := interactionSector (C : Finset (ExternalInsertionVertex E S))
  have hpart := (ExternalInsertion.componentPartition_assembleDiagram π heven σ) S F hconnected
  have hsector : T = (ExternalInsertion.interactionBlock σ) S B :=
    (ExternalInsertion.componentInteractionSector_eq π heven σ) S d hpart C B hB
  have hcount : d.externalPairCount C = B.1.card / 2 :=
    congrArg (fun t : Finset (Fin (2 * E)) => t.card / 2) hB
  have hcards : 2 * T.card + d.externalPairCount C =
      2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2 := by
    rw [hsector, hcount]
  have hpair :
      (d.restrictComponent C).pairing.transport
        (finCongr (congrArg (fun k : ℕ => 2 * k) hcards)).symm =
      (F B).pairing := by
    let k : Fin (2 * (2 * T.card + d.externalPairCount C)) ≃
        Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2)) :=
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
    rw [(ExternalInsertion.componentDiagramLeg_eq_blockLeg π heven σ) S d hpart C B hB
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm i),
      (ExternalInsertion.componentDiagramLeg_eq_blockLeg π heven σ) S d hpart C B hB
        (congrArg (fun k : ℕ => 2 * k) hcards) (k.symm ((F B).pairing.partner i))]
    simpa only [k, Equiv.apply_symm_apply] using (ExternalInsertion.assembleDiagram_partner π heven σ) S F B i
  have hpairHeq : HEq (d.restrictComponent C).pairing (F B).pairing :=
    Combinatorics.Pairing.heq_of_finCongr_transport hcards _ _ hpair
  have hsrc : HEq (d.restrictComponent C).externalLabel (F B).externalLabel := by
    exact ((ExternalInsertion.componentExternalFamily_heq π heven) S d C B hB
      d.externalLabel).trans (heq_of_eq (funext
        ((ExternalInsertion.assembleDiagram_externalLabel π heven σ) S F B)))
  have hvertex : HEq (d.restrictComponent C).vertexLabel (F B).vertexLabel := by
    apply HEq.symm
    refine heq_subtypeFunctions_of_finset_eq
      (F B).vertexLabel (d.restrictComponent C).vertexLabel hsector.symm ?_
    intro v
    have hidx :
        (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩ : ↥S) =
          ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
      apply Subtype.ext
      rfl
    have hlabel := (ExternalInsertion.assembleDiagram_vertexLabel π heven σ) S F B v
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
