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
abbrev ExternalInsertionBlockLayout.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) :=
  ∀ B : layout.partition.parts,
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
noncomputable def ExternalInsertionBlockLayout.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) :
    layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel) ≃
      {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) // HasNoVacuumComponent d.vertexGraph} //
        d.1.vertexGraph.componentPartition = layout.vertexPartition Finset.univ} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨⟨layout.assembleDiagram S (fun B => (F B).1),
      layout.hasNoVacuumComponent_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)⟩,
      layout.componentPartition_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        layout.assembleDiagram S (fun B => (F B).1) =
          layout.assembleDiagram S (fun B => (G B).1) :=
      congrArg (fun d => d.1.1) h
    have hf := layout.assembleDiagram_injective S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨⟨d, hVac⟩, hlayout⟩
    let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
    let parts := VertexDiagram.componentDecompositionEquiv D
    have hπ : parts.1 = d.vertexGraph.componentPartition :=
      d.vertexDiagram_componentPartition
    have hext : externalComponentPartition d.vertexGraph = layout.partition := by
      apply Finpartition.eq_of_part_eq_on
      intro i _
      rw [externalComponentPartition_part_eq_toLeft_componentBlock]
      change (d.vertexGraph.componentPartition.part (Sum.inl i)).toLeft = _
      rw [hlayout, layout.vertexPartition_part_toLeft,
        layout.vertexEquiv_external, layout.sourceEquiv_fst]
    let r : d.vertexGraph.componentPartition.parts ≃ layout.partition.parts :=
      (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
        (Equiv.subtypeEquivRight (fun _ => by rw [hext]))
    let C (B : layout.partition.parts) := r.symm B
    have hC (B : layout.partition.parts) : (C B).1.toLeft = B.1 := by
      have h := vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac (C B)
      change ((r (C B) : layout.partition.parts) : Finset (Fin (2 * E))) = _ at h
      rw [show r (C B) = B from r.apply_symm_apply B] at h
      exact h.symm
    let c (B : layout.partition.parts) : parts.1.parts :=
      ⟨(C B).1, by rw [hπ]; exact (C B).2⟩
    have hmem (B : layout.partition.parts) (v : ExternalInsertionVertex E S) :
        v ∈ (C B).1 ↔ (layout.vertexEquiv S v).1 = B :=
      layout.mem_component_iff_vertexOwner S d hlayout (C B) B (hC B) v
    have hleg (B : layout.partition.parts) (p : Fin (2 * (2 * S.card + E))) :
        externalInsertionVertexOfLeg p ∈ (C B).1 ↔
          (layout.legEquiv S p).1 = B := by
      rw [hmem, layout.vertexEquiv_vertexOfLeg]
    let vEquiv (B : layout.partition.parts) :
        ExternalInsertionVertex (B.1.card / 2) (layout.interactionBlock S B) ≃ ↥(C B).1 :=
      (Equiv.sigmaSubtype B).symm.trans
        ((layout.vertexEquiv S).subtypeEquiv (hmem B)).symm
    let K (B : layout.partition.parts) := (parts.2 (c B)).1
    let iLeg (B : layout.partition.parts) :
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
    let e (B : layout.partition.parts) :
        Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2)) ≃
          (Σ v : ↥(C B).1,
            Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
              ((K B).vertexLabel v)) :=
      ((Equiv.sigmaSubtype B).symm.trans
        ((layout.legEquiv S).subtypeEquiv (hleg B)).symm).trans
        ((d.vertexDiagramLegEquiv.subtypeEquiv (fun p => by
          rw [d.vertexDiagramLegEquiv_vertex])).trans (iLeg B))
    have hinclude (B : layout.partition.parts)
        (p : Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))) :
        D.includeLeg (D.vertexGraph.componentPartitionOn.le (c B).2) (e B p) =
          d.vertexDiagramLegEquiv ((layout.legEquiv S).symm ⟨B, p⟩) := by
      rfl
    let F (B : layout.partition.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          (layout.interactionBlock S B) :=
      { externalLabel := fun i => d.externalLabel (layout.sourceEquiv.symm ⟨B, i⟩)
        vertexLabel := fun v => d.vertexLabel ((layout.interactionEquiv S).symm ⟨B, v⟩)
        pairing := (K B).pairing.transport (e B) }
    have hpartner (B : layout.partition.parts)
        (p : Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))) :
        d.pairing.partner ((layout.legEquiv S).symm ⟨B, p⟩) =
          (layout.legEquiv S).symm ⟨B, (F B).pairing.partner p⟩ := by
      apply d.vertexDiagramLegEquiv.injective
      rw [← hinclude B ((F B).pairing.partner p)]
      have h := D.restrictComponent_partner (c B).2 (e B p)
      rw [hinclude B p] at h
      change D.pairing.partner
        (d.vertexDiagramLegEquiv ((layout.legEquiv S).symm ⟨B, p⟩)) =
        D.includeLeg (D.vertexGraph.componentPartitionOn.le (c B).2)
          ((K B).pairing.partner (e B p)) at h
      rw [show D.pairing = d.pairing.transport d.vertexDiagramLegEquiv.symm from
        d.vertexDiagram_pairing, PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.symm_apply_apply] at h
      simpa only [F, PairingOn.transport_partner, Equiv.apply_symm_apply] using h
    have hRound : layout.assembleDiagram S F = d := by
      rw [layout.assembleDiagram_eq]
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel (layout.sourceEquiv.symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel ((layout.interactionEquiv S).symm_apply_apply v)
      · apply PairingOn.ext
        apply Equiv.ext
        intro p
        obtain ⟨⟨B, i⟩, rfl⟩ := (layout.legEquiv S).symm.surjective p
        change ((PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
          (layout.legEquiv S)).partner ((layout.legEquiv S).symm ⟨B, i⟩) = _
        rw [PairingOn.transport_partner, Equiv.apply_symm_apply,
          PairingOn.sigmaCongrRight_partner]
        exact (hpartner B i).symm
    refine ⟨fun B => ⟨F B, ?_⟩, ?_⟩
    · have hvertex (p : Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))) :
          (e B p).1 = vEquiv B (externalInsertionVertexOfLeg p) := by
        apply Subtype.ext
        change (d.vertexDiagramLegEquiv ((layout.legEquiv S).symm ⟨B, p⟩)).1.1 =
          (layout.vertexEquiv S).symm ⟨B, externalInsertionVertexOfLeg p⟩
        rw [d.vertexDiagramLegEquiv_vertex]
        apply (layout.vertexEquiv S).injective
        rw [layout.vertexEquiv_vertexOfLeg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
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

/-- A physical layout whose owner of each ambient vertex is prescribed
by the block of the corresponding shuffled local slot. -/
noncomputable abbrev ExternalInsertionBlockLayout.ofFamilyShuffle
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size N) :
    ExternalInsertionBlockLayout E N where
  partition := π
  evenBlocks := heven
  interactionOwner v := (σ.slotEquiv.symm v).1

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        (ExternalInsertionBlockLayout.ofFamilyShuffle π heven data.2).ConnectedBlockFamily
          (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let L (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) :=
    ExternalInsertionBlockLayout.ofFamilyShuffle π heven z.2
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
        {v : V // v.1.vertexGraph.componentPartition = (L z).vertexPartition S} :=
    { toFun := fun d => ⟨d.1.1, by
        let p := d.1
        have ho : owner p = (L z).interactionOwner := by
          have h := congrArg e.symm d.2
          rw [show zOf d.1 = e (owner p) from rfl, e.symm_apply_apply] at h
          exact h
        have hv (v : ExternalInsertionVertex E S) :
            ((L z).vertexEquiv S v).1 = reindex p (component p v) := by
          cases v with
          | inl i =>
            apply Subtype.ext
            rw [(L z).vertexEquiv_external, (L z).sourceEquiv_fst, hproj]
            change π.part i = (p.1.1.vertexGraph.componentBlock (Sum.inl i)).toLeft
            rw [← externalComponentPartition_part_eq_toLeft_componentBlock, p.2]
          | inr i =>
            change (L z).interactionOwner i.1 = owner p i.1
            exact (congrFun ho i.1).symm
        apply Finpartition.eq_of_part_eq_on
        intro v _
        ext w
        change w ∈ p.1.1.vertexGraph.componentBlock v ↔
          w ∈ ((L z).vertexPartition S).part v
        rw [p.1.1.vertexGraph.mem_componentBlock,
          p.1.1.vertexGraph.reachable_comm,
          ← p.1.1.vertexGraph.componentBlock_eq_iff_reachable,
          (L z).mem_vertexPartition_part, hv v, hv w]
        exact ⟨fun h => congrArg (reindex p) (Subtype.ext h),
          fun h => congrArg Subtype.val ((reindex p).injective h)⟩⟩
      invFun := fun v => by
        have hp : externalComponentPartition v.1.1.vertexGraph = π := by
          apply Finpartition.eq_of_part_eq_on
          intro i _
          rw [externalComponentPartition_part_eq_toLeft_componentBlock]
          change (v.1.1.vertexGraph.componentPartition.part (Sum.inl i)).toLeft = _
          rw [v.2, (L z).vertexPartition_part_toLeft,
            (L z).vertexEquiv_external, (L z).sourceEquiv_fst]
        let p : P := ⟨v.1, hp⟩
        have ho : owner p = (L z).interactionOwner := by
          funext i
          apply Subtype.ext
          change ((reindex p (component p (Sum.inr ⟨i, Finset.mem_univ i⟩))) :
            Finset (Fin (2 * E))) = _
          rw [hproj]
          change (v.1.1.vertexGraph.componentPartition.part
            (Sum.inr ⟨i, Finset.mem_univ i⟩)).toLeft = _
          rw [v.2, (L z).vertexPartition_part_toLeft, (L z).vertexEquiv_interaction]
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
      ((L z).connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel)).symm)

end Common
end SecondQuantization
