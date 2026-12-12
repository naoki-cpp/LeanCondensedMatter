import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ConnectedAssembly
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import Mathlib.Logic.Equiv.Set

set_option linter.style.header false

/-!
# Fixed-size external component enumeration

Identify the finite fibers of physical diagrams with owner assignments and
connected component families of prescribed interaction sizes.
-/

namespace SecondQuantization
namespace Common

variable {E N : ℕ}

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
  let assoc := Equiv.sigmaAssoc
    (fun s : π.parts → ℕ => fun τ : Combinatorics.FamilySlotShuffleTo s N =>
      (((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
          (E := E) (N := N) π heven).symm ⟨s, τ⟩).1).ConnectedBlockFamily
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel))
  exact (Equiv.subtypeEquiv (e.trans assoc)
    (q := fun p => p.1 = size) (fun _ => Iff.rfl)).trans
      (Equiv.sigmaSubtype size)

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

end Common
end SecondQuantization
