import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.InteractionOrder

set_option linter.style.header false

/-!
# Connected external-insertion diagram assemblies and finite sums

Connected-block family equivalences and the fixed external-partition
bijection with interaction-size vectors and owner shuffles.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N)

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block is required to be preconnected, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ExternalInsertion.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*} :=
  ∀ B : π.parts,
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        ((ExternalInsertion.interactionBlock σ) (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
noncomputable def ExternalInsertion.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ExternalInsertion.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π σ ≃
      {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition = ExternalInsertion.vertexPartition π heven σ Finset.univ} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ExternalInsertion.assembleDiagram π heven σ S (fun B => (F B).1),
      ExternalInsertion.componentPartition_assembleDiagram π heven σ S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (F B).1) =
          (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (G B).1) :=
      congrArg Subtype.val h
    have hf := (ExternalInsertion.assembleDiagram_injective π heven σ) S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨d, hlayout⟩
    have hVac := ExternalInsertion.hasNoVacuumComponent_of_partition_eq π heven σ S d.vertexGraph hlayout
    have hext := ExternalInsertion.externalComponentPartition_eq π heven σ S d.vertexGraph hlayout
    let r : d.vertexGraph.componentPartition.parts ≃ π.parts :=
      (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
        (Equiv.subtypeEquivRight (fun _ => by rw [hext]))
    let C (B : π.parts) := r.symm B
    have hC (B : π.parts) : (C B).1.toLeft = B.1 := by
      have h := vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac (C B)
      change ((r (C B) : π.parts) : Finset (Fin (2 * E))) = _ at h
      rw [show r (C B) = B from r.apply_symm_apply B] at h
      exact h.symm
    have hsector (B : π.parts) :
        interactionSector (C B).1 = ExternalInsertion.interactionBlock σ S B :=
      ExternalInsertion.componentInteractionSector_eq π heven σ S d hlayout (C B) B (hC B)
    have hcount (B : π.parts) : d.externalPairCount (C B) = B.1.card / 2 :=
      congrArg (fun t : Finset (Fin (2 * E)) => t.card / 2) (hC B)
    have hcards (B : π.parts) :
        2 * (2 * (interactionSector (C B).1).card + d.externalPairCount (C B)) =
          2 * (2 * (ExternalInsertion.interactionBlock σ S B).card + B.1.card / 2) := by
      rw [hsector B, hcount B]
    let k (B : π.parts) := finCongr (hcards B)
    let F (B : π.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          (ExternalInsertion.interactionBlock σ S B) :=
      { externalLabel := fun i => d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
        vertexLabel := fun v => d.vertexLabel ((ExternalInsertion.interactionEquiv σ S).symm ⟨B, v⟩)
        pairing := (d.restrictComponent (C B)).pairing.transport (k B).symm }
    have hleg (B : π.parts) (p : Fin (2 * (2 * (ExternalInsertion.interactionBlock σ S B).card + B.1.card / 2))) :
        d.componentDiagramLeg (C B) ((k B).symm p) =
          (ExternalInsertion.legEquiv π heven σ S).symm ⟨B, p⟩ := by
      rw [ExternalInsertion.componentDiagramLeg_eq_blockLeg π heven σ S d hlayout
        (C B) B (hC B) (hcards B)]
      simp only [k, Equiv.apply_symm_apply]
    have hpartner (B : π.parts)
        (p : Fin (2 * (2 * (ExternalInsertion.interactionBlock σ S B).card + B.1.card / 2))) :
        d.pairing.partner ((ExternalInsertion.legEquiv π heven σ S).symm ⟨B, p⟩) =
          (ExternalInsertion.legEquiv π heven σ S).symm ⟨B, (F B).pairing.partner p⟩ := by
      rw [← hleg B p, ← hleg B ((F B).pairing.partner p)]
      change d.pairing.partner (d.componentDiagramLeg (C B) ((k B).symm p)) =
        d.componentDiagramLeg (C B) ((k B).symm
          (((d.restrictComponent (C B)).pairing.transport (k B).symm).partner p))
      rw [PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply]
      exact (d.componentDiagramLeg_restrictComponent_pairing_partner (C B) ((k B).symm p)).symm
    have hF (B : π.parts) : HEq (d.restrictComponent (C B)) (F B) :=
      ExternalInsertion.restrictComponent_heq_of_coordinates π heven σ S d hlayout
        (C B) B (hC B) (F B) (fun _ => rfl) (fun _ => rfl) (hpartner B)
    have hRound : (ExternalInsertion.assembleDiagram π heven σ) S F = d := by
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm_apply_apply v)
      · apply PairingOn.ext
        apply Equiv.ext
        intro p
        obtain ⟨⟨B, i⟩, rfl⟩ := ((ExternalInsertion.legEquiv π heven σ) S).symm.surjective p
        rw [ExternalInsertion.assembleDiagram_partner π heven σ]
        exact (hpartner B i).symm
    refine ⟨fun B => ⟨F B, ?_⟩, ?_⟩
    · exact ExternalInsertionDiagram.preconnected_of_heq
        (hcount B) (hsector B) (d.restrictComponent (C B)) (F B) (hF B)
        (d.restrictComponent_preconnected (C B))
    · exact Subtype.ext hRound

end

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ExternalInsertion.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        ExternalInsertion.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π data.2 := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.1.1.vertexGraph d.1.2).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [d.2]))
  have hproj (d : P) (C : d.1.1.vertexGraph.componentPartition.parts) :
      ((reindex d C : π.parts) : Finset (Fin (2 * E))) = C.1.toLeft :=
    vacuumFreeComponentsEquivExternalBlocks_apply d.1.1.vertexGraph d.1.2 C
  let component (d : P) (v : ExternalInsertionVertex E S) :
      d.1.1.vertexGraph.componentPartition.parts :=
    ⟨d.1.1.vertexGraph.componentBlock v,
      d.1.1.vertexGraph.componentBlock_mem_componentPartition v⟩
  let owner (d : P) (v : Fin N) : π.parts :=
    reindex d (component d (Sum.inr ⟨v, Finset.mem_univ v⟩))
  let zOf (d : P) := e (owner d)
  let fiberEquiv (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) :
      {d : P // zOf d = z} ≃
        {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
          d.vertexGraph.componentPartition = ExternalInsertion.vertexPartition π heven z.2 S} :=
    { toFun := fun d => ⟨d.1.1.1, by
        let p := d.1
        have ho : owner p = (fun i => (z.2.slotEquiv.symm i).1) := by
          have h := congrArg e.symm d.2
          rw [show zOf d.1 = e (owner p) from rfl, e.symm_apply_apply] at h
          exact h
        have hv (v : ExternalInsertionVertex E S) :
            ((ExternalInsertion.vertexEquiv π heven z.2) S v).1 = reindex p (component p v) := by
          cases v with
          | inl i =>
            apply Subtype.ext
            rw [(ExternalInsertion.vertexEquiv_external π heven z.2), (ExternalInsertion.sourceEquiv_fst π heven), hproj]
            change π.part i = (p.1.1.vertexGraph.componentBlock (Sum.inl i)).toLeft
            rw [← externalComponentPartition_part_eq_toLeft_componentBlock, p.2]
          | inr i =>
            change (z.2.slotEquiv.symm i.1).1 = owner p i.1
            exact (congrFun ho i.1).symm
        apply Finpartition.eq_of_part_eq_on
        intro v _
        ext w
        change w ∈ p.1.1.vertexGraph.componentBlock v ↔
          w ∈ ((ExternalInsertion.vertexPartition π heven z.2) S).part v
        rw [p.1.1.vertexGraph.mem_componentBlock,
          p.1.1.vertexGraph.reachable_comm,
          ← p.1.1.vertexGraph.componentBlock_eq_iff_reachable,
          (ExternalInsertion.mem_vertexPartition_part π heven z.2), hv v, hv w]
        exact ⟨fun h => congrArg (reindex p) (Subtype.ext h),
          fun h => congrArg Subtype.val ((reindex p).injective h)⟩⟩
      invFun := fun v => by
        have hp := ExternalInsertion.externalComponentPartition_eq π heven z.2 S v.1.vertexGraph v.2
        let p : P := ⟨⟨v.1, ExternalInsertion.hasNoVacuumComponent_of_partition_eq π heven z.2 S v.1.vertexGraph v.2⟩, hp⟩
        have ho : owner p = (fun i => (z.2.slotEquiv.symm i).1) := by
          funext i
          apply Subtype.ext
          change ((reindex p (component p (Sum.inr ⟨i, Finset.mem_univ i⟩))) :
            Finset (Fin (2 * E))) = _
          rw [hproj]
          change (v.1.vertexGraph.componentPartition.part
            (Sum.inr ⟨i, Finset.mem_univ i⟩)).toLeft = _
          rw [v.2, (ExternalInsertion.vertexPartition_part_toLeft π heven z.2), (ExternalInsertion.vertexEquiv_interaction π heven z.2)]
          rfl
        refine ⟨p, ?_⟩
        apply e.symm.injective
        change e.symm (e (owner p)) = e.symm z
        rw [e.symm_apply_apply]
        exact ho
      left_inv := fun d => Subtype.ext (Subtype.ext rfl)
      right_inv := fun v => Subtype.ext rfl }
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      (ExternalInsertion.connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm)

end Common
end SecondQuantization
