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
  {F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
    ∀ B, (F B).vertexGraph.Preconnected}

/-- A preconnected family is equivalently a choice of a preconnected
diagram for each external block. The equivalence is exact: the common
ambient interaction vertex labels remain in their assigned fibers. -/
def ExternalInsertionBlockLayout.connectedBlockFamilyEquivPi
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) :
    layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) ≃
      (∀ B : layout.partition.parts,
        {d : ExternalInsertionDiagram ExternalLabel InternalLabel
          ((B : Finset (Fin (2 * E))).card / 2) N
          (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
            d.vertexGraph.Preconnected}) where
  toFun F B := ⟨F.1 B, F.2 B⟩
  invFun F := ⟨fun B => (F B).1, fun B => (F B).2⟩
  left_inv F := by
    apply Subtype.ext
    funext B
    rfl
  right_inv F := by
    funext B
    apply Subtype.ext
    rfl

open Classical in
/-- Summing a multiplicative weight over all independent connected-block
families gives the product of the individual block sums. This is a
finite algebraic factorization: no ordered-simplex integral or fermionic
sign is factored before summing the physical interaction-order shuffles. -/
theorem ExternalInsertionBlockLayout.sum_connectedBlockFamilies_prod
    {ExternalLabel InternalLabel M : Type*}
    [Fintype ExternalLabel] [Fintype InternalLabel] [CommSemiring M]
    (layout : ExternalInsertionBlockLayout E N)
    (weight : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) → M) :
    (∑ F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel),
      ∏ B, weight B (F.1 B)) =
      ∏ B : layout.partition.parts,
        ∑ d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel
            ((B : Finset (Fin (2 * E))).card / 2) N
            (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
              d.vertexGraph.Preconnected},
          weight B d.1 := by
  classical
  calc
    (∑ F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel), ∏ B, weight B (F.1 B)) =
      ∑ F : (∀ B : layout.partition.parts,
          {d : ExternalInsertionDiagram ExternalLabel InternalLabel
            ((B : Finset (Fin (2 * E))).card / 2) N
            (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
              d.vertexGraph.Preconnected}),
        ∏ B, weight B (F B).1 := by
          convert (Equiv.sum_comp
            (layout.connectedBlockFamilyEquivPi
              (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel))
            (fun F => ∏ B, weight B (F B).1)) using 1
          rfl
    _ = _ :=
      (Fintype.prod_sum (fun (B : layout.partition.parts)
        (d : {d : ExternalInsertionDiagram
          ExternalLabel InternalLabel
            ((B : Finset (Fin (2 * E))).card / 2) N
            (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
              d.vertexGraph.Preconnected}) => weight B d.1)).symm

open Classical in
/-- Independent connected diagrams can be summed separately even after
restricting each block by a local predicate. A simultaneous family
predicate is exactly the product of the blockwise indicators, so no
physical diagram or zero-interaction block is counted twice. -/
theorem ExternalInsertionBlockLayout.sum_connectedBlockFamilies_prod_if
    {ExternalLabel InternalLabel M : Type*}
    [Fintype ExternalLabel] [Fintype InternalLabel] [CommSemiring M]
    (layout : ExternalInsertionBlockLayout E N)
    (condition : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) → Prop)
    (weight : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) → M) :
    (∑ F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel),
      if ∀ B, condition B (F.1 B) then
        ∏ B, weight B (F.1 B)
      else 0) =
      ∏ B : layout.partition.parts,
        ∑ d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel
            ((B : Finset (Fin (2 * E))).card / 2) N
            (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
              d.vertexGraph.Preconnected},
          if condition B d.1 then weight B d.1 else 0 := by
  classical
  have hindicator
      (F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel)) :
      (if ∀ B, condition B (F.1 B) then
        ∏ B, weight B (F.1 B)
      else 0) =
        ∏ B, if condition B (F.1 B) then weight B (F.1 B) else 0 := by
    by_cases h : ∀ B, condition B (F.1 B)
    · simp [h]
    · obtain ⟨B, hB⟩ := not_forall.mp h
      simp only [h, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ B) (by simp [hB])
  calc
    (∑ F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel),
      if ∀ B, condition B (F.1 B) then
        ∏ B, weight B (F.1 B)
      else 0) =
      ∑ F : layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel),
        ∏ B, if condition B (F.1 B) then weight B (F.1 B) else 0 := by
      apply Finset.sum_congr rfl
      intro F _
      exact hindicator F
    _ = _ := layout.sum_connectedBlockFamilies_prod
      (fun B d => if condition B d then weight B d else 0)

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
    (fun F => ⟨⟨layout.assembleDiagram S F.1,
      layout.hasNoVacuumComponent_assembleDiagram S F.1 F.2⟩,
      layout.externalBlockLayout_assembleDiagram_eq F.1 F.2 anchor⟩) ?_
  constructor
  · intro F G h
    apply Subtype.ext
    exact layout.assembleDiagram_injective S
      (congrArg (fun d => d.1.1) h)
  · rintro ⟨⟨d, hVac⟩, hlayout⟩
    change d.externalBlockLayout hVac anchor = layout at hlayout
    subst layout
    refine ⟨⟨(d.externalBlockLayout hVac anchor).restrictBlock S d
      (d.externalBlockLayout_partner_block hVac anchor),
      d.restrictPhysicalBlocks_preconnected hVac anchor⟩, ?_⟩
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
    ⟨⟨(L z.1).assembleDiagram S z.2.1,
      (L z.1).hasNoVacuumComponent_assembleDiagram S z.2.1 z.2.2⟩,
      ((L z.1).externalComponentPartition_assembleDiagram S z.2.1 z.2.2).trans
        (e.symm z.1).2⟩
  have hLayout (z : A) :
      (f z).1.1.externalBlockLayout (f z).1.2 anchor = L z.1 :=
    (L z.1).externalBlockLayout_assembleDiagram_eq z.2.1 z.2.2 anchor
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨x, F⟩ ⟨y, G⟩ h
    have hp := congrArg (fun d : P => d.1.1.externalBlockLayout d.1.2 anchor) h
    have hxy : x = y := e.symm.injective (Subtype.ext
      ((hLayout ⟨x, F⟩).symm.trans (hp.trans (hLayout ⟨y, G⟩))))
    subst y
    have hf : F = G := Subtype.ext ((L x).assembleDiagram_injective S
      (congrArg (fun d : P => d.1.1) h))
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
