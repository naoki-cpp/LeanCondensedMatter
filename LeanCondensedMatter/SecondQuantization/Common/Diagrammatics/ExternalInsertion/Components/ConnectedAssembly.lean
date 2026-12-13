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
    have hreach (u v : ExternalInsertionVertex E S) :
        d.vertexGraph.Reachable u v ↔
          (layout.vertexEquiv S u).1 = (layout.vertexEquiv S v).1 := by
      rw [← d.vertexGraph.mem_componentBlock v u]
      change u ∈ d.vertexGraph.componentPartition.part v ↔ _
      rw [hlayout, layout.mem_vertexPartition_part, eq_comm]
    have hblock (p : Fin (2 * (2 * S.card + E))) :
        (layout.legEquiv S (d.pairing.partner p)).1 = (layout.legEquiv S p).1 := by
      rw [← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S (d.pairing.partner p)),
        ← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S p)]
      exact (hreach _ _).mp
        (d.pairing.vertexGraph_reachable_partner (externalInsertionVertexOfLeg (E := E)) p)
    let Q := d.pairing.transport (layout.legEquiv S).symm
    have hQ (x : Σ B : layout.partition.parts,
        Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))) :
        (Q.partner x).1 = x.1 := by
      have hx := hblock ((layout.legEquiv S).symm x)
      simpa only [Q, PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.apply_symm_apply] using hx
    let F (B : layout.partition.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          (layout.interactionBlock S B) :=
      { externalLabel := fun i => d.externalLabel (layout.sourceEquiv.symm ⟨B, i⟩)
        vertexLabel := fun v => d.vertexLabel ((layout.interactionEquiv S).symm ⟨B, v⟩)
        pairing := Q.sigmaFiberPairing hQ B }
    have hRound : layout.assembleDiagram S F = d := by
      rw [layout.assembleDiagram_eq]
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel (layout.sourceEquiv.symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel ((layout.interactionEquiv S).symm_apply_apply v)
      · change (PairingOn.sigmaCongrRight (Q.sigmaFiberPairing hQ)).transport
          (layout.legEquiv S) = d.pairing
        rw [PairingOn.sigmaCongrRight_sigmaFiberPairing]
        exact (PairingOn.transportEquiv (layout.legEquiv S)).apply_symm_apply d.pairing
    refine ⟨fun B => ⟨F B, ?_⟩, ?_⟩
    · intro u v
      let f := fun w : ExternalInsertionVertex (B.1.card / 2)
          (layout.interactionBlock S B) => (layout.vertexEquiv S).symm ⟨B, w⟩
      have hf : Function.Injective f := by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout.vertexEquiv S).symm.injective h)).2
      have hAdj (a b : ExternalInsertionVertex (B.1.card / 2)
          (layout.interactionBlock S B)) :
          d.vertexGraph.Adj (f a) (f b) ↔ (F B).vertexGraph.Adj a b := by
        have h : (layout.assembleDiagram S F).vertexGraph.Adj (f a) (f b) ↔
            (F B).vertexGraph.Adj a b := (layout.blockGraphEmbedding S F B).map_adj_iff
        rw [hRound] at h
        exact h
      apply SimpleGraph.reachable_of_closed_image f hf (fun a b h => (hAdj a b).mp h)
      · intro a z haz
        have hz := (hreach (f a) z).mp haz.reachable
        obtain ⟨⟨C, w⟩, rfl⟩ := (layout.vertexEquiv S).symm.surjective z
        simp only [f, Equiv.apply_symm_apply] at hz
        change B = C at hz
        subst C
        exact ⟨w, rfl⟩
      · apply (hreach (f u) (f v)).mpr
        simp only [f, Equiv.apply_symm_apply]
    · exact Subtype.ext (Subtype.ext hRound)

/-- A physical layout whose owner of each ambient vertex is prescribed
by the block of the corresponding shuffled local slot. -/
noncomputable def ExternalInsertionBlockLayout.ofFamilyShuffle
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
          rfl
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
