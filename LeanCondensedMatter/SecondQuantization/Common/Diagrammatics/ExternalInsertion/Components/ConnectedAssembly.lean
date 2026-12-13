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

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block is required to be preconnected, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ExternalInsertion.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) :=
  ∀ B : π.parts,
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        ((ExternalInsertion.interactionBlock σ) (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
noncomputable def ExternalInsertion.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) :
    (ExternalInsertion.ConnectedBlockFamily π σ) (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel) ≃
      {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) // HasNoVacuumComponent d.vertexGraph} //
        d.1.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) Finset.univ} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨⟨(ExternalInsertion.assembleDiagram π heven σ) S (fun B => (F B).1),
      (ExternalInsertion.hasNoVacuumComponent_assembleDiagram π heven σ) S (fun B => (F B).1) (fun B => (F B).2)⟩,
      (ExternalInsertion.componentPartition_assembleDiagram π heven σ) S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (F B).1) =
          (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (G B).1) :=
      congrArg (fun d => d.1.1) h
    have hf := (ExternalInsertion.assembleDiagram_injective π heven σ) S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨⟨d, hVac⟩, hlayout⟩
    let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
    let parts := VertexDiagram.componentDecompositionEquiv D
    have hπ : parts.1 = d.vertexGraph.componentPartition :=
      d.vertexDiagram_componentPartition
    have hext : externalComponentPartition d.vertexGraph = π := by
      apply Finpartition.eq_of_part_eq_on
      intro i _
      rw [externalComponentPartition_part_eq_toLeft_componentBlock]
      change (d.vertexGraph.componentPartition.part (Sum.inl i)).toLeft = _
      rw [hlayout, (ExternalInsertion.vertexPartition_part_toLeft π heven σ),
        (ExternalInsertion.vertexEquiv_external π heven σ), (ExternalInsertion.sourceEquiv_fst π heven)]
    let r : d.vertexGraph.componentPartition.parts ≃ π.parts :=
      (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
        (Equiv.subtypeEquivRight (fun _ => by rw [hext]))
    let C (B : π.parts) := r.symm B
    have hC (B : π.parts) : (C B).1.toLeft = B.1 := by
      have h := vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac (C B)
      change ((r (C B) : π.parts) : Finset (Fin (2 * E))) = _ at h
      rw [show r (C B) = B from r.apply_symm_apply B] at h
      exact h.symm
    let c (B : π.parts) : parts.1.parts :=
      ⟨(C B).1, by rw [hπ]; exact (C B).2⟩
    have hmem (B : π.parts) (v : ExternalInsertionVertex E S) :
        v ∈ (C B).1 ↔ ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = B :=
      (ExternalInsertion.mem_component_iff_vertexOwner π heven σ) S d hlayout (C B) B (hC B) v
    have hleg (B : π.parts) (p : Fin (2 * (2 * S.card + E))) :
        externalInsertionVertexOfLeg p ∈ (C B).1 ↔
          ((ExternalInsertion.legEquiv π heven σ) S p).1 = B := by
      rw [hmem, (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ)]
    let vEquiv (B : π.parts) :
        ExternalInsertionVertex (B.1.card / 2) ((ExternalInsertion.interactionBlock σ) S B) ≃ ↥(C B).1 :=
      (Equiv.sigmaSubtype B).symm.trans
        (((ExternalInsertion.vertexEquiv π heven σ) S).subtypeEquiv (hmem B)).symm
    let K (B : π.parts) := (parts.2 (c B)).1
    let iLeg (B : π.parts) :
        {p : (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
          Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
            (D.vertexLabel v)) // p.1.1 ∈ (C B).1} ≃
          (Σ v : ↥(C B).1,
            Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
              ((K B).vertexLabel v)) :=
      { toFun := fun p => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩
        invFun := fun p => ⟨D.includeLeg
          (D.vertexGraph.componentPartitionOn.le (c B).2) p, p.1.2⟩
        left_inv := by rintro ⟨⟨⟨v, hv⟩, p⟩, hp⟩; rfl
        right_inv := by rintro ⟨⟨v, hv⟩, p⟩; rfl }
    let e (B : π.parts) :
        Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2)) ≃
          (Σ v : ↥(C B).1,
            Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
              ((K B).vertexLabel v)) :=
      ((Equiv.sigmaSubtype B).symm.trans
        (((ExternalInsertion.legEquiv π heven σ) S).subtypeEquiv (hleg B)).symm).trans
        ((d.vertexDiagramLegEquiv.subtypeEquiv (fun p => by
          rw [d.vertexDiagramLegEquiv_vertex])).trans (iLeg B))
    have hinclude (B : π.parts)
        (p : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))) :
        D.includeLeg (D.vertexGraph.componentPartitionOn.le (c B).2) (e B p) =
          d.vertexDiagramLegEquiv (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩) := by
      rfl
    let F (B : π.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          ((ExternalInsertion.interactionBlock σ) S B) :=
      { externalLabel := fun i => d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
        vertexLabel := fun v => d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)
        pairing := (K B).pairing.transport (e B) }
    have hpartner (B : π.parts)
        (p : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))) :
        d.pairing.partner (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩) =
          ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, (F B).pairing.partner p⟩ := by
      apply d.vertexDiagramLegEquiv.injective
      rw [← hinclude B ((F B).pairing.partner p)]
      have h := D.restrictComponent_partner (c B).2 (e B p)
      rw [hinclude B p] at h
      change D.pairing.partner
        (d.vertexDiagramLegEquiv (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩)) =
        D.includeLeg (D.vertexGraph.componentPartitionOn.le (c B).2)
          ((K B).pairing.partner (e B p)) at h
      rw [show D.pairing = d.pairing.transport d.vertexDiagramLegEquiv.symm from
        d.vertexDiagram_pairing, PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.symm_apply_apply] at h
      simpa only [F, PairingOn.transport_partner, Equiv.apply_symm_apply] using h
    have hRound : (ExternalInsertion.assembleDiagram π heven σ) S F = d := by
      rw [(ExternalInsertion.assembleDiagram_eq π heven σ)]
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm_apply_apply v)
      · apply PairingOn.ext
        apply Equiv.ext
        intro p
        obtain ⟨⟨B, i⟩, rfl⟩ := ((ExternalInsertion.legEquiv π heven σ) S).symm.surjective p
        change ((PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
          ((ExternalInsertion.legEquiv π heven σ) S)).partner (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, i⟩) = _
        rw [PairingOn.transport_partner, Equiv.apply_symm_apply,
          PairingOn.sigmaCongrRight_partner]
        exact (hpartner B i).symm
    refine ⟨fun B => ⟨F B, ?_⟩, ?_⟩
    · have hvertex (p : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))) :
          (e B p).1 = vEquiv B (externalInsertionVertexOfLeg p) := by
        apply Subtype.ext
        change (d.vertexDiagramLegEquiv (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩)).1.1 =
          ((ExternalInsertion.vertexEquiv π heven σ) S).symm ⟨B, externalInsertionVertexOfLeg p⟩
        rw [d.vertexDiagramLegEquiv_vertex]
        apply ((ExternalInsertion.vertexEquiv π heven σ) S).injective
        rw [(ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      let iso : (F B).vertexGraph ≃g (K B).vertexGraph := by
        change ((K B).pairing.transport (e B)).vertexGraph externalInsertionVertexOfLeg ≃g
          (K B).pairing.vertexGraph Sigma.fst
        have hi := ((K B).pairing.transport (e B)).vertexGraphTransportIso
          (e B) externalInsertionVertexOfLeg Sigma.fst (vEquiv B) hvertex
        rw [PairingOn.transport_symm_transport] at hi
        exact hi
      intro u v
      exact (SimpleGraph.Iso.reachable_iff (φ := iso) (u := u) (v := v)).mp
        ((parts.2 (c B)).2.1 (iso u) (iso v))
    · exact Subtype.ext (Subtype.ext hRound)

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
        (ExternalInsertion.ConnectedBlockFamily π data.2)
          (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) := by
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
        {v : V // v.1.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven z.2) S} :=
    { toFun := fun d => ⟨d.1.1, by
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
        have hp : externalComponentPartition v.1.1.vertexGraph = π := by
          apply Finpartition.eq_of_part_eq_on
          intro i _
          rw [externalComponentPartition_part_eq_toLeft_componentBlock]
          change (v.1.1.vertexGraph.componentPartition.part (Sum.inl i)).toLeft = _
          rw [v.2, (ExternalInsertion.vertexPartition_part_toLeft π heven z.2),
            (ExternalInsertion.vertexEquiv_external π heven z.2), (ExternalInsertion.sourceEquiv_fst π heven)]
        let p : P := ⟨v.1, hp⟩
        have ho : owner p = (fun i => (z.2.slotEquiv.symm i).1) := by
          funext i
          apply Subtype.ext
          change ((reindex p (component p (Sum.inr ⟨i, Finset.mem_univ i⟩))) :
            Finset (Fin (2 * E))) = _
          rw [hproj]
          change (v.1.1.vertexGraph.componentPartition.part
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
      ((ExternalInsertion.connectedBlockFamilyEquivFiber π heven z.2)
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel)).symm)

end Common
end SecondQuantization
