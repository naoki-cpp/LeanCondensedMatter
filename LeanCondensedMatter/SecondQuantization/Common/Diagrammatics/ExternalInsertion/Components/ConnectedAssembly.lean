import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockOrder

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
physical vacuum-free diagrams with that actual layout. -/
noncomputable def ExternalInsertionBlockLayout.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (anchor : Fin (2 * E)) :
    layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel) ≃
      {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) // HasNoVacuumComponent d.vertexGraph} //
        d.1.externalBlockLayout d.2 anchor = layout} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨⟨layout.assembleDiagram S (fun B => (F B).1),
      layout.hasNoVacuumComponent_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)⟩,
      layout.externalBlockLayout_assembleDiagram_eq (fun B => (F B).1) (fun B => (F B).2) anchor⟩) ?_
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
    change d.externalBlockLayout hVac anchor = layout at hlayout
    subst layout
    refine ⟨fun B => ⟨(d.externalBlockLayout hVac anchor).restrictBlock S d
      (d.externalBlockLayout_partner_block hVac anchor) B,
      d.restrictPhysicalBlocks_preconnected hVac anchor B⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (d.externalBlockLayout hVac anchor).assembleDiagram_restrictBlock S d
      (d.externalBlockLayout_partner_block hVac anchor)

/-- A prescribed external partition determines every physical block
layout uniquely once the owner of each ambient interaction vertex is
fixed. The external parity witnesses are propositions, not additional
diagram data. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionOwnerEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {layout : ExternalInsertionBlockLayout E N // layout.partition = π} ≃
      (Fin N → π.parts) where
  toFun x := by
    rcases x with ⟨⟨partition, even, owner⟩, hp⟩
    cases hp
    exact owner
  invFun owner :=
    ⟨⟨π, heven, owner⟩, rfl⟩
  left_inv x := by
    obtain ⟨⟨partition, even, owner⟩, hp⟩ := x
    cases hp
    rfl
  right_inv owner := by
    rfl

/-- For a **fixed physical external-source partition**, layouts of all
ambient interaction vertices are in exact bijection with a variable
family of local vertex cardinalities and the shuffle interleaving those
vertices. This is the owner/shuffle reindexing required to upgrade the
genuine local Dyson shuffle-orbit factorization to a coefficientwise
partition identity.

The map is bijective even when some connected external blocks have no
interaction vertices, and counts no additional internal permutations. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {layout : ExternalInsertionBlockLayout E N // layout.partition = π} ≃
      Σ size : π.parts → ℕ, FamilySlotShuffleTo size N := by
  classical
  exact (ExternalInsertionBlockLayout.fixedPartitionOwnerEquiv π heven).trans
    (ownerSizeShuffleEquiv (ι := π.parts) (total := N))

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        (((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv (E := E) (N := N) π heven).symm data).1).ConnectedBlockFamily (ExternalLabel := ExternalLabel)
            (InternalLabel := InternalLabel) := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv (N := N) π heven
  let L (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) := (e.symm z).1
  let layoutOf (d : P) :
      {layout : ExternalInsertionBlockLayout E N // layout.partition = π} :=
    ⟨d.1.1.externalBlockLayout d.1.2 anchor, d.2⟩
  let zOf (d : P) := e (layoutOf d)
  let fiberEquiv (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) :
      {d : P // zOf d = z} ≃
        {v : V // v.1.externalBlockLayout v.2 anchor = L z} :=
    { toFun := fun d => ⟨d.1.1, by
        have h := congrArg (fun y => (e.symm y).1) d.2
        simpa only [zOf, e.symm_apply_apply, layoutOf, L] using h⟩
      invFun := fun v => ⟨⟨v.1,
        (congrArg ExternalInsertionBlockLayout.partition v.2).trans (e.symm z).2⟩, by
          apply e.symm.injective
          rw [show zOf _ = e (layoutOf _) from rfl, e.symm_apply_apply]
          exact Subtype.ext v.2⟩
      left_inv := fun d => Subtype.ext (Subtype.ext rfl)
      right_inv := fun v => Subtype.ext rfl }
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      ((L z).connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) anchor).symm)

end Common
end SecondQuantization
