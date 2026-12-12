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
  let A := Σ z : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
    (L z).ConnectedBlockFamily (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel)
  let f (z : A) : P :=
    ⟨⟨(L z.1).assembleDiagram S (fun B => (z.2 B).1),
      (L z.1).hasNoVacuumComponent_assembleDiagram S (fun B => (z.2 B).1) (fun B => (z.2 B).2)⟩,
      ((L z.1).externalComponentPartition_assembleDiagram S (fun B => (z.2 B).1) (fun B => (z.2 B).2)).trans
        (e.symm z.1).2⟩
  have hLayout (z : A) :
      (f z).1.1.externalBlockLayout (f z).1.2 anchor = L z.1 :=
    (L z.1).externalBlockLayout_assembleDiagram_eq (fun B => (z.2 B).1) (fun B => (z.2 B).2) anchor
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨x, F⟩ ⟨y, G⟩ h
    have hp := congrArg (fun d : P => d.1.1.externalBlockLayout d.1.2 anchor) h
    have hxy : x = y := e.symm.injective (Subtype.ext
      ((hLayout ⟨x, F⟩).symm.trans (hp.trans (hLayout ⟨y, G⟩))))
    subst y
    have hd :
        (L x).assembleDiagram S (fun B => (F B).1) =
          (L x).assembleDiagram S (fun B => (G B).1) :=
      congrArg (fun d : P => d.1.1) h
    have hf' := (L x).assembleDiagram_injective S hd
    have hf : F = G := by
      funext B
      exact Subtype.ext (congrFun hf' B)
    subst G
    rfl
  · intro d
    let l : {layout : ExternalInsertionBlockLayout E N // layout.partition = π} :=
      ⟨d.1.1.externalBlockLayout d.1.2 anchor, d.2⟩
    let z := e l
    have hl : L z = l.1 := congrArg Subtype.val (e.symm_apply_apply l)
    obtain ⟨F, hF⟩ :=
      ((L z).connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) anchor).surjective
          ⟨d.1, hl.symm⟩
    have hval := congrArg
      (fun p : {v : V // v.1.externalBlockLayout v.2 anchor = L z} => p.1) hF
    refine ⟨⟨z, F⟩, ?_⟩
    apply Subtype.ext
    exact hval

end Common
end SecondQuantization
