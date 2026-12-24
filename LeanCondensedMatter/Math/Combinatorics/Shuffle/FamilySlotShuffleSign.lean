import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Logic.Equiv.Sum
import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign
import Mathlib.GroupTheory.Perm.Sign

set_option linter.style.header false

/-!
# Signs of relative family shuffles

The relative permutation between two shuffles of the same family of ordered blocks has sign given
by the sum of their ordered inter-block inversion counts. The binary splitting formula is the
specialization to two ordered blocks.
-/

namespace Combinatorics

open scoped BigOperators

private theorem relativeBlockInversionCount_self
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i : ι) :
    relativeBlockInversionCount σ.slotEquiv τ.slotEquiv i i = 0 := by
  classical
  unfold relativeBlockInversionCount
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  simp only [(σ.strictMono i).lt_iff_lt, (τ.strictMono i).lt_iff_lt]
  by_cases hpq : p < q
  · simp [hpq, asymm hpq]
  · simp [hpq]

/-- For two orders of contiguous blocks, only exchanges between odd-sized
blocks affect the relative permutation sign. The rank functions describe the
two block orders; no assumption is needed on ranks of empty blocks. -/
theorem FamilySlotShuffleTo.ambientRelabel_sign_eq_oddBlockInversions
    {ι R S : Type*} [Fintype ι] [LinearOrder R] [LinearOrder S]
    {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (r : ι → R) (s : ι → S)
    (hσ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨j, q⟩) ↔ r i < r j)
    (hτ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (τ.slotEquiv ⟨i, p⟩ < τ.slotEquiv ⟨j, q⟩) ↔ s i < s j) :
    Equiv.Perm.sign (σ.ambientRelabel τ) =
      (-1 : ℤˣ) ^ (∑ i : ι, ∑ j : ι,
        if r i < r j ∧ s j < s i then (size i % 2) * (size j % 2) else 0) := by
  classical
  rw [FamilySlotShuffleTo.ambientRelabel, sign_relative_eq_pow_relativeBlockInversionCount]
  refine pow_eq_pow_of_modEq (n := 2) ?_ (by decide)
  refine Nat.ModEq.sum fun i _ => Nat.ModEq.sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [relativeBlockInversionCount_self, Nat.ModEq]
  · unfold relativeBlockInversionCount
    simp_rw [hσ i j hij, hτ j i (Ne.symm hij)]
    by_cases hr : r i < r j <;> by_cases hs : s j < s i <;>
      simp [hr, hs, Nat.ModEq, Nat.mul_mod]

private theorem relativeBlockInversionCount_add_swap_mod_two
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i j : ι) (hij : i ≠ j) :
    Nat.ModEq 2
      (relativeBlockInversionCount σ.slotEquiv τ.slotEquiv i j +
        relativeBlockInversionCount σ.slotEquiv τ.slotEquiv j i)
      (σ.blockInversionCount i j + τ.blockInversionCount i j) := by
  classical
  rw [σ.blockInversionCount_of_ne hij, τ.blockInversionCount_of_ne hij]
  unfold relativeBlockInversionCount
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  refine Nat.ModEq.sum fun p _ => Nat.ModEq.sum fun q _ => ?_
  have htag : (⟨i, p⟩ : Σ k, Fin (size k)) ≠ ⟨j, q⟩ :=
    fun h => hij (congrArg Sigma.fst h)
  rcases lt_or_gt_of_ne (σ.slotEquiv.injective.ne htag) with hσ | hσ <;>
    rcases lt_or_gt_of_ne (τ.slotEquiv.injective.ne htag) with hτ | hτ <;>
    simp [hσ, hτ, asymm hσ, asymm hτ, Nat.ModEq]

/-- Relative shuffle signs use the sum of the inversion counts in any common block order. -/
theorem FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    Equiv.Perm.sign (σ.ambientRelabel τ) =
      (-1 : ℤˣ) ^
        (σ.orderedBlockInversionCount blockOrder +
          τ.orderedBlockInversionCount blockOrder) := by
  rw [FamilySlotShuffleTo.ambientRelabel, sign_relative_eq_pow_relativeBlockInversionCount]
  refine pow_eq_pow_of_modEq (n := 2) ?_ (by decide)
  classical
  rw [finset_sum_sum_eq_sum_diag_add_sum_offDiag Finset.univ
    (relativeBlockInversionCount σ.slotEquiv τ.slotEquiv)]
  simp only [relativeBlockInversionCount_self, Finset.sum_const_zero, zero_add]
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  rw [← Finset.sum_add_distrib]
  refine (finset_sum_offDiag_modEq_of_pair_add_modEq_of_order 2 Finset.univ blockOrder
    blockOrder.injective.injOn (relativeBlockInversionCount σ.slotEquiv τ.slotEquiv)
    (fun i j => σ.blockInversionCount i j + τ.blockInversionCount i j)
    (fun i _ j _ hij => relativeBlockInversionCount_add_swap_mod_two σ τ i j
      (fun h => hij.ne (congrArg blockOrder h)))).trans ?_
  refine Nat.ModEq.sum fun p _ => ?_
  by_cases h : blockOrder p.1 < blockOrder p.2 <;> simp [h, Nat.ModEq]

private def binaryBlockTagEquiv (m n : ℕ) :
    (Σ b : Bool, Fin (if b then n else m)) ≃ Fin m ⊕ Fin n := by
  refine (Equiv.sigmaCongrRight ?_).trans (Equiv.sumEquivSigmaBool (Fin m) (Fin n)).symm
  intro b
  cases b <;> exact Equiv.refl _

private def binaryBlockShuffle {m n total : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin total)
    (hleft : StrictMono (fun i : Fin m => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin n => e (Sum.inr j))) :
    FamilySlotShuffleTo (fun b : Bool => if b then n else m) total where
  slotEquiv := (binaryBlockTagEquiv m n).trans e
  strictMono := by
    intro b
    cases b with
    | false => exact hleft
    | true => exact hright

private theorem binaryBlockShuffle_orderedBlockInversionCount
    {m n total : ℕ} (e : Fin m ⊕ Fin n ≃ Fin total)
    (hleft : StrictMono (fun i : Fin m => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin n => e (Sum.inr j))) :
    (binaryBlockShuffle e hleft hright).orderedBlockInversionCount
        finTwoEquiv.symm =
      ∑ i : Fin m, ∑ j : Fin n,
        if e (Sum.inr j) < e (Sum.inl i) then 1 else 0 := by
  classical
  let s := binaryBlockShuffle e hleft hright
  have hoff : (Finset.univ : Finset Bool).offDiag =
      {(false, true), (true, false)} := by decide
  change s.orderedBlockInversionCount finTwoEquiv.symm = _
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  rw [hoff]
  change (if (0 : Fin 2) < 1 then s.blockInversionCount false true else 0) +
      (if (1 : Fin 2) < 0 then s.blockInversionCount true false else 0) = _
  rw [ite_eq_left (by decide), ite_eq_right (by decide), add_zero]
  exact s.blockInversionCount_of_ne (show false ≠ true by decide)

/-- For two order-preserving splittings of the same ambient finite positions,
the sign of the relative permutation is the sum of their respective
right-before-left inter-sector position-inversion counts, modulo two. -/
theorem sign_relative_binarySplittings_eq_inversionCounts
    {m n total : ℕ}
    (fixed mixed : Fin m ⊕ Fin n ≃ Fin total)
    (hfixedLeft : StrictMono (fun i : Fin m => fixed (Sum.inl i)))
    (hfixedRight : StrictMono (fun j : Fin n => fixed (Sum.inr j)))
    (hmixedLeft : StrictMono (fun i : Fin m => mixed (Sum.inl i)))
    (hmixedRight : StrictMono (fun j : Fin n => mixed (Sum.inr j))) :
    Equiv.Perm.sign (fixed.symm.trans mixed) =
      (-1 : ℤˣ) ^
        ((∑ i : Fin m, ∑ j : Fin n,
            if fixed (Sum.inr j) < fixed (Sum.inl i) then 1 else 0) +
          (∑ i : Fin m, ∑ j : Fin n,
            if mixed (Sum.inr j) < mixed (Sum.inl i) then 1 else 0)) := by
  let s := binaryBlockShuffle fixed hfixedLeft hfixedRight
  let t := binaryBlockShuffle mixed hmixedLeft hmixedRight
  have hrelative : s.ambientRelabel t = fixed.symm.trans mixed := by
    apply Equiv.ext
    intro p
    exact congrArg mixed ((binaryBlockTagEquiv m n).apply_symm_apply (fixed.symm p))
  rw [← hrelative, s.ambientRelabel_sign_eq_orderedBlockInversionCount_add t finTwoEquiv.symm,
    binaryBlockShuffle_orderedBlockInversionCount fixed hfixedLeft hfixedRight,
    binaryBlockShuffle_orderedBlockInversionCount mixed hmixedLeft hmixedRight]

end Combinatorics
