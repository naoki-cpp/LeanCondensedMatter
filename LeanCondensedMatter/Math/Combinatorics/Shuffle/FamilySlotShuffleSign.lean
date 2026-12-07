import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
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

private theorem familyBlockDisagreementCount_self
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i : ι) :
    familyBlockDisagreementCount σ.slotEquiv τ.slotEquiv i i = 0 := by
  classical
  unfold familyBlockDisagreementCount
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  simp only [(σ.strictMono i).lt_iff_lt, (τ.strictMono i).lt_iff_lt]
  by_cases hpq : p < q
  · simp [hpq, asymm hpq]
  · simp [hpq]

/-- For two orders of contiguous blocks, only exchanges between odd-sized
blocks affect the relative permutation sign. The rank functions describe the
two block orders; no assumption is needed on ranks of empty blocks. -/
theorem FamilySlotShuffleTo.ambientRelabel_sign_eq_oddBlockInversions
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (r s : ι → ℕ)
    (hσ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨j, q⟩) ↔ r i < r j)
    (hτ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (τ.slotEquiv ⟨i, p⟩ < τ.slotEquiv ⟨j, q⟩) ↔ s i < s j) :
    Equiv.Perm.sign (σ.ambientRelabel τ) =
      (-1 : ℤˣ) ^ (∑ i : ι, ∑ j : ι,
        if r i < r j ∧ s j < s i then (size i % 2) * (size j % 2) else 0) := by
  classical
  rw [FamilySlotShuffleTo.ambientRelabel, sign_relative_eq_pow_familyBlockDisagreementCount]
  refine pow_eq_pow_of_modEq (n := 2) ?_ (by decide)
  refine Nat.ModEq.sum ?_
  intro i _
  refine Nat.ModEq.sum ?_
  intro j _
  by_cases hij : i = j
  · subst j
    simp [familyBlockDisagreementCount_self, Nat.ModEq]
  · unfold familyBlockDisagreementCount
    have hji : j ≠ i := fun h => hij h.symm
    simp_rw [hσ i j hij, hτ j i hji]
    by_cases hr : r i < r j <;> by_cases hs : s j < s i <;>
      simp [hr, hs, Nat.ModEq, Nat.mul_mod]

private theorem familyBlockDisagreementCount_add_swap_mod_two
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i j : ι) (hij : i ≠ j) :
    Nat.ModEq 2
      (familyBlockDisagreementCount σ.slotEquiv τ.slotEquiv i j +
        familyBlockDisagreementCount σ.slotEquiv τ.slotEquiv j i)
      (σ.blockInversionCount i j + τ.blockInversionCount i j) := by
  classical
  rw [σ.blockInversionCount_of_ne hij, τ.blockInversionCount_of_ne hij]
  unfold familyBlockDisagreementCount
  have hswap :
      (∑ p : Fin (size j), ∑ q : Fin (size i),
        if σ.slotEquiv ⟨j, p⟩ < σ.slotEquiv ⟨i, q⟩ then
          if τ.slotEquiv ⟨i, q⟩ < τ.slotEquiv ⟨j, p⟩ then 1 else 0
        else 0) =
      ∑ p : Fin (size i), ∑ q : Fin (size j),
        if σ.slotEquiv ⟨j, q⟩ < σ.slotEquiv ⟨i, p⟩ then
          if τ.slotEquiv ⟨i, p⟩ < τ.slotEquiv ⟨j, q⟩ then 1 else 0
        else 0 := by
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [← Finset.sum_add_distrib]
  refine Nat.ModEq.sum ?_
  intro p _
  refine Nat.ModEq.sum ?_
  intro q _
  have htag : (⟨i, p⟩ : Σ k, Fin (size k)) ≠ ⟨j, q⟩ := by
    intro h
    exact hij (congrArg Sigma.fst h)
  have hσne : σ.slotEquiv ⟨i, p⟩ ≠ σ.slotEquiv ⟨j, q⟩ :=
    σ.slotEquiv.injective.ne htag
  have hτne : τ.slotEquiv ⟨i, p⟩ ≠ τ.slotEquiv ⟨j, q⟩ :=
    τ.slotEquiv.injective.ne htag
  rcases lt_or_gt_of_ne hσne with hσ | hσ <;>
    rcases lt_or_gt_of_ne hτne with hτ | hτ <;>
    simp [hσ, hτ, asymm hσ, asymm hτ, Nat.ModEq]


private theorem sum_blockDisagreementCount_mod_two
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    Nat.ModEq 2
      (∑ i : ι, ∑ j : ι, familyBlockDisagreementCount σ.slotEquiv τ.slotEquiv i j)
      (σ.orderedBlockInversionCount blockOrder +
        τ.orderedBlockInversionCount blockOrder) := by
  classical
  let rel := familyBlockDisagreementCount σ.slotEquiv τ.slotEquiv
  let selected := fun i j : ι =>
    if blockOrder i < blockOrder j then
      σ.blockInversionCount i j + τ.blockInversionCount i j
    else 0
  have hfull :
      (∑ i : ι, ∑ j : ι, rel i j) =
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, rel p.1 p.2 := by
    calc
      (∑ i : ι, ∑ j : ι, rel i j) =
          ∑ p ∈ (Finset.univ : Finset ι) ×ˢ Finset.univ, rel p.1 p.2 := by
        rw [Finset.sum_product]
      _ = ∑ p ∈ (Finset.univ : Finset ι).offDiag, rel p.1 p.2 := by
        rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
        simp [rel, familyBlockDisagreementCount_self]
  rw [hfull]
  have hsum :=
    finset_sum_offDiag_modEq_of_pair_add_modEq_of_order
      2 (Finset.univ : Finset ι) blockOrder
      (fun _ _ _ _ h => blockOrder.injective h) rel
      (fun i j => σ.blockInversionCount i j + τ.blockInversionCount i j)
      (fun i _ j _ hij => familyBlockDisagreementCount_add_swap_mod_two σ τ i j hij)
  change Nat.ModEq 2 (∑ p ∈ (Finset.univ : Finset ι).offDiag, rel p.1 p.2)
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, selected p.1 p.2) at hsum
  have hselected :
      (∑ p ∈ (Finset.univ : Finset ι).offDiag, selected p.1 p.2) =
        σ.orderedBlockInversionCount blockOrder +
          τ.orderedBlockInversionCount blockOrder := by
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hlt : blockOrder p.1 < blockOrder p.2 <;>
      simp [selected, hlt]
  rw [hselected] at hsum
  exact hsum

theorem FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    Equiv.Perm.sign (σ.ambientRelabel τ) =
      (-1 : ℤˣ) ^
        (σ.orderedBlockInversionCount blockOrder +
          τ.orderedBlockInversionCount blockOrder) := by
  rw [FamilySlotShuffleTo.ambientRelabel, sign_relative_eq_pow_familyBlockDisagreementCount]
  exact pow_eq_pow_of_modEq (n := 2)
    (sum_blockDisagreementCount_mod_two σ τ blockOrder) (by decide)

private def binaryBlockTagEquiv (m n : ℕ) :
    (Σ b : Bool, Fin (if b then n else m)) ≃ Fin m ⊕ Fin n where
  toFun
    | ⟨false, p⟩ => Sum.inl p
    | ⟨true, p⟩ => Sum.inr p
  invFun
    | Sum.inl p => ⟨false, p⟩
    | Sum.inr p => ⟨true, p⟩
  left_inv := by
    rintro ⟨b, p⟩
    cases b <;> rfl
  right_inv := by
    rintro (p | p) <;> rfl

private def binaryBlockOrder : Bool ≃ Fin (Fintype.card Bool) where
  toFun b := if b then 1 else 0
  invFun p := p = 1
  left_inv b := by
    cases b <;> decide
  right_inv p := by
    fin_cases p <;> decide

private noncomputable def binaryBlockShuffle {m n total : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin total)
    (hleft : StrictMono (fun i : Fin m => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin n => e (Sum.inr j))) :
    FamilySlotShuffleTo (fun b : Bool => if b then n else m) total where
  slotEquiv := (binaryBlockTagEquiv m n).trans e
  strictMono := by
    intro b
    cases b with
    | false => simpa [binaryBlockTagEquiv] using hleft
    | true => simpa [binaryBlockTagEquiv] using hright

private theorem binaryBlockShuffle_orderedBlockInversionCount
    {m n total : ℕ} (e : Fin m ⊕ Fin n ≃ Fin total)
    (hleft : StrictMono (fun i : Fin m => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin n => e (Sum.inr j))) :
    (binaryBlockShuffle e hleft hright).orderedBlockInversionCount
        binaryBlockOrder =
      ∑ i : Fin m, ∑ j : Fin n,
        if e (Sum.inr j) < e (Sum.inl i) then 1 else 0 := by
  classical
  let s := binaryBlockShuffle e hleft hright
  have hoff : (Finset.univ : Finset Bool).offDiag =
      {(false, true), (true, false)} := by decide
  have hbool : s.orderedBlockInversionCount binaryBlockOrder =
      s.blockInversionCount false true := by
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    rw [hoff]
    change (if (0 : Fin 2) < 1 then s.blockInversionCount false true else 0) +
        (if (1 : Fin 2) < 0 then s.blockInversionCount true false else 0) =
        s.blockInversionCount false true
    simp
  change s.orderedBlockInversionCount binaryBlockOrder = _
  rw [hbool, FamilySlotShuffleTo.blockInversionCount_of_ne s (by decide)]
  rfl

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
    change mixed ((binaryBlockTagEquiv m n)
      ((binaryBlockTagEquiv m n).symm (fixed.symm p))) =
        mixed (fixed.symm p)
    simp
  have hsign :=
    FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
      s t binaryBlockOrder
  rw [hrelative,
    binaryBlockShuffle_orderedBlockInversionCount fixed hfixedLeft hfixedRight,
    binaryBlockShuffle_orderedBlockInversionCount mixed hmixedLeft hmixedRight] at hsign
  exact hsign

/-- An even fixed shuffle has no residual sign after the mixed shuffle is
corrected by its inter-sector inversions. The block sizes are arbitrary;
the local reordering may act on either block. -/
theorem sign_global_mul_binaryInversions_eq_local
    {m n total : ℕ} (fixed mixed : Fin m ⊕ Fin n ≃ Fin total)
    (localPerm : Equiv.Perm (Fin m ⊕ Fin n))
    (globalPerm : Equiv.Perm (Fin total))
    (hcomposition : mixed = localPerm.trans (fixed.trans globalPerm))
    (hfixedLeft : StrictMono (fun i : Fin m => fixed (Sum.inl i)))
    (hfixedRight : StrictMono (fun j : Fin n => fixed (Sum.inr j)))
    (hmixedLeft : StrictMono (fun i : Fin m => mixed (Sum.inl i)))
    (hmixedRight : StrictMono (fun j : Fin n => mixed (Sum.inr j)))
    (hfixed : (∑ i : Fin m, ∑ j : Fin n,
      if fixed (Sum.inr j) < fixed (Sum.inl i) then 1 else 0 : ℕ) % 2 = 0) :
    Equiv.Perm.sign globalPerm *
      (-1 : ℤˣ) ^ (∑ i : Fin m, ∑ j : Fin n,
        if mixed (Sum.inr j) < mixed (Sum.inl i) then 1 else 0) =
      Equiv.Perm.sign localPerm := by
  have hcounts := sign_relative_binarySplittings_eq_inversionCounts
    fixed mixed hfixedLeft hfixedRight hmixedLeft hmixedRight
  have hrelative : Equiv.Perm.sign (fixed.symm.trans mixed) =
      Equiv.Perm.sign globalPerm * Equiv.Perm.sign localPerm := by
    rw [hcomposition, sign_relative_equiv_trans]
  rw [hrelative, pow_add,
    Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) _, hfixed, pow_zero, one_mul] at hcounts
  rw [← hcounts, ← mul_assoc, Int.units_mul_self, one_mul]

end Combinatorics
