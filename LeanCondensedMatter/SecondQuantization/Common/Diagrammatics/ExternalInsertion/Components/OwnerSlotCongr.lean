import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ConnectedAssembly
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import Mathlib.Logic.Equiv.Set

set_option linter.style.header false

/-!
# Physical interaction-owner transport

A permutation of all ambient interaction vertices changes their physical
owners, while the external partition and its increasing source order stay
fixed. Every local interaction block is transported by an exact finite
equivalence. This is the combinatorial setup for comparing the canonical
Dyson term of an assembled diagram with its full owner-shuffle orbit.
-/

namespace SecondQuantization
namespace Common

variable {E N : ℕ}

/-- Transport the physical owner assignment along a relabeling of all
ambient interaction vertices, leaving the external source partition fixed. -/
noncomputable def ExternalInsertionBlockLayout.ownerSlotCongr
    (layout : ExternalInsertionBlockLayout E N)
    (e : Fin N ≃ Fin N) : ExternalInsertionBlockLayout E N where
  partition := layout.partition
  evenBlocks := layout.evenBlocks
  interactionOwner v := layout.interactionOwner (e.symm v)

/-- The physical owner is transported by precomposition with the inverse
ambient permutation. -/
@[simp]
theorem ExternalInsertionBlockLayout.ownerSlotCongr_interactionOwner
    (layout : ExternalInsertionBlockLayout E N)
    (e : Fin N ≃ Fin N) (v : Fin N) :
    (layout.ownerSlotCongr e).interactionOwner (e v) =
      layout.interactionOwner v := by
  simp [ExternalInsertionBlockLayout.ownerSlotCongr]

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

/-- The actual physical fixed-external-partition Wick-diagram fiber,
restricted to one realized interaction-size vector, is in exact
bijection with a physical owner shuffle and a connected family on its
assigned interaction blocks. This is a restriction of the existing
physical size/shuffle equivalence, not a second enumeration. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionPhysicalFixedSizeEquiv
    {ExternalLabel InternalLabel : Type*}
    (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    (size : π.parts → ℕ) :
    {d : {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
        (Finset.univ : Finset (Fin N)) //
        HasNoVacuumComponent d.vertexGraph} //
        externalComponentPartition d.1.vertexGraph = π} //
      ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
        (E := E) (N := N) (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel) anchor π heven) d).1.1 = size} ≃
      Σ τ : Combinatorics.FamilySlotShuffleTo size N,
        (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
          (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) := by
  classical
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    (E := E) (N := N) (ExternalLabel := ExternalLabel)
    (InternalLabel := InternalLabel) anchor π heven
  let slice :
      {p : (Σ data : (Σ s : π.parts → ℕ,
          Combinatorics.FamilySlotShuffleTo s N),
          (((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
              (E := E) (N := N) π heven).symm data).1).ConnectedBlockFamily
            (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel)) //
        p.1.1 = size} ≃
        Σ τ : Combinatorics.FamilySlotShuffleTo size N,
          (ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ).ConnectedBlockFamily
            (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) := {
    toFun := by
      rintro ⟨⟨⟨s, τ⟩, F⟩, hs⟩
      change s = size at hs
      subst s
      exact ⟨τ, F⟩
    invFun := by
      rintro ⟨τ, F⟩
      exact ⟨⟨⟨size, τ⟩, F⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨⟨s, τ⟩, F⟩, hs⟩
      change s = size at hs
      cases hs
      rfl
    right_inv := by
      rintro ⟨τ, F⟩
      rfl
  }
  exact (Equiv.subtypeEquiv e (q := fun p => p.1.1 = size)
    (fun _ => Iff.rfl)).trans slice

/-- Switching a fixed-size physical owner shuffle is exactly
transporting the interaction owner function by the ambient permutation.
The external source partition remains literally the same. -/
theorem ExternalInsertionBlockLayout.ofFamilyShuffle_ownerSlotCongr
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ τ : Combinatorics.FamilySlotShuffleTo size N) :
    (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ownerSlotCongr
        (σ.ambientRelabel τ) =
      ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ := by
  apply ExternalInsertionBlockLayout.ext_of_partition_owner
    (left := (ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).ownerSlotCongr
      (σ.ambientRelabel τ))
    (right := ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ)
    rfl
  intro v
  change
    ((σ.slotEquiv.symm ((σ.ambientRelabel τ).symm v)).1 :
      Finset (Fin (2 * E))) =
    ((τ.slotEquiv.symm v).1 : Finset (Fin (2 * E)))
  simp [Combinatorics.FamilySlotShuffleTo.ambientRelabel]



/-- The actual interaction vertices owned by a fixed external block
have exactly its prescribed shuffle size, including zero-size blocks. -/
theorem ExternalInsertionBlockLayout.ofFamilyShuffle_interactionBlock_card
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size N)
    (B : π.parts) :
    ((ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ).interactionBlock
      (Finset.univ : Finset (Fin N)) B).card = size B := by
  classical
  have h := σ.card_ownerFiber B
  rw [Fintype.card_subtype] at h
  change ((Finset.univ : Finset (Fin N)).filter
    (fun v => (σ.slotEquiv.symm v).1 = B)).card = size B
  exact h

/-- View an ambient permutation on the full Fin N slot set as a
permutation of its corresponding full interaction slot subtype. -/
def fullInteractionSlotEquiv (e : Fin N ≃ Fin N) :
    ↥(Finset.univ : Finset (Fin N)) ≃
    ↥(Finset.univ : Finset (Fin N)) :=
  e.subtypeEquiv (fun _ => by simp only [Finset.mem_univ])

/-- Relabeling a full physical diagram transports its actual interaction
owners. The external block is unchanged by the graph isomorphism. -/
theorem ExternalInsertionDiagram.externalBlockLayout_slotCongr
    {ExternalLabel InternalLabel : Type*}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
      (Finset.univ : Finset (Fin N)))
    (e : Fin N ≃ Fin N) (hVac : HasNoVacuumComponent d.vertexGraph)
    (hVac' : HasNoVacuumComponent (d.slotCongr (fullInteractionSlotEquiv e)).vertexGraph)
    (anchor : Fin (2 * E)) :
    (d.slotCongr (fullInteractionSlotEquiv e)).externalBlockLayout hVac' anchor =
      (d.externalBlockLayout hVac anchor).ownerSlotCongr e := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let D := d.slotCongr (fullInteractionSlotEquiv e)
  let iso := d.slotCongrVertexGraphIso (fullInteractionSlotEquiv e)
  apply ExternalInsertionBlockLayout.ext_of_partition_owner
  · exact d.slotCongr_externalComponentPartition (fullInteractionSlotEquiv e)
  · intro v
    let w : ↥S := ⟨e.symm v, Finset.mem_univ _⟩
    let u : ↥S := ⟨v, Finset.mem_univ _⟩
    change ((D.externalBlockLayout hVac' anchor).interactionOwner u.1 :
      Finset (Fin (2 * E))) =
        ((d.externalBlockLayout hVac anchor).interactionOwner w.1 : Finset (Fin (2 * E)))
    rw [D.externalBlockLayout_interactionOwner hVac' anchor u,
      d.externalBlockLayout_interactionOwner hVac anchor w,
      vacuumFreeComponentsEquivExternalBlocks_apply,
      vacuumFreeComponentsEquivExternalBlocks_apply]
    ext a
    rw [Finset.mem_toLeft, Finset.mem_toLeft, D.vertexGraph.mem_componentBlock,
      d.vertexGraph.mem_componentBlock]
    have hu : iso (Sum.inr w) = Sum.inr u := by
      change Sum.inr (fullInteractionSlotEquiv e w) = Sum.inr u
      congr 1
      apply Subtype.ext
      exact e.apply_symm_apply v
    have ha : iso (Sum.inl a) = Sum.inl a := rfl
    simpa only [hu, ha] using
      (SimpleGraph.Iso.reachable_iff (φ := iso) (u := Sum.inr w) (v := Sum.inl a))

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

end Common
end SecondQuantization
