import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions

set_option linter.style.header false

/-!
# Component crossing parity and family shuffles

The residual crossing parity of a pairing decomposition is the ordered block-inversion parity
of a compatible family shuffle. The component endpoint orientations may be reversed.
-/

namespace Combinatorics

variable {ι : Type*} {F : ι → Type*} [∀ B, Fintype (F B)]

/-- The residual crossing parity of a pairing decomposition is the ordered block-inversion parity
of any family shuffle that agrees with its pair endpoints. The block order remains explicit. -/
theorem PairingOn.interComponentCrossingCount_mod_two_eq_orderedBlockInversionCount
    {total : ℕ} [Fintype ι] {size : ι → ℕ} (pairing : PairingOn (Fin total))
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ Fin (size B))
    (shuffle : FamilySlotShuffleTo size total)
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (shuffle.slotEquiv ⟨B, endpointEquiv B (p, 0)⟩,
          shuffle.slotEquiv ⟨B, endpointEquiv B (p, 1)⟩) ∨
      (e ⟨B, p⟩).1 =
        (shuffle.slotEquiv ⟨B, endpointEquiv B (p, 1)⟩,
          shuffle.slotEquiv ⟨B, endpointEquiv B (p, 0)⟩))
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    pairing.interComponentCrossingCount e % 2 =
      shuffle.orderedBlockInversionCount blockOrder % 2 := by
  classical
  have hpair : ∀ B C : ι, B ≠ C →
      Nat.ModEq 2
        (pairing.componentCrossingCount e B C + pairing.componentCrossingCount e C B)
        (shuffle.blockInversionCount B C) := by
    intro B C hBC
    change (pairing.componentCrossingCount e B C +
      pairing.componentCrossingCount e C B) % 2 = shuffle.blockInversionCount B C % 2
    rw [← pairing.componentGeometricCrossingCount_eq_oriented_add e B C,
      shuffle.blockInversionCount_of_ne hBC]
    exact pairing.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
      e endpointEquiv (fun B p => shuffle.slotEquiv ⟨B, p⟩) hposition B C hBC
  exact finset_sum_offDiag_modEq_of_pair_add_modEq_of_order
    2 (Finset.univ : Finset ι) blockOrder
    (fun _ _ _ _ h => blockOrder.injective h)
    (fun B C => pairing.componentCrossingCount e B C)
    (fun B C => shuffle.blockInversionCount B C)
    (fun B _ C _ hBC => hpair B C hBC)

end Combinatorics
