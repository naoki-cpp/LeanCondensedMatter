import LeanCondensedMatter.Combinatorics.Shuffle.FamilySlotShuffleInversions
import LeanCondensedMatter.Combinatorics.ExchangeSign
import LeanCondensedMatter.Combinatorics.FiniteSumModEq
import Mathlib.GroupTheory.Perm.Fin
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

/-- The permutation carrying each slot in `σ`'s ambient order to that same tagged slot in `τ`'s
ambient order. -/
noncomputable def FamilySlotShuffleTo.relativePerm {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) : Equiv.Perm (Fin total) :=
  σ.slotEquiv.symm.trans τ.slotEquiv

private def permInversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if π j < π i then 1 else 0

private theorem ite_lt_eq_neg_one_pow {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (if a < b then (1 : ℤˣ) else -1) = (-1) ^ (if b < a then 1 else 0) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [ite_eq_left h, ite_eq_right (asymm h), pow_zero]
  · exact absurd h hab
  · rw [ite_eq_right (asymm h), ite_eq_left h, pow_one]

private theorem sign_eq_neg_one_pow_permInversionCount {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ permInversionCount π := by
  classical
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  unfold permInversionCount
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact ite_lt_eq_neg_one_pow (π i) (π j) (π.injective.ne hij)

private noncomputable def familyBlockDisagreementCount
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i j : ι) : ℕ :=
  ∑ p : Fin (size i), ∑ q : Fin (size j),
    if σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨j, q⟩ then
      if τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩ then 1 else 0
    else 0

private theorem sum_Ioi_eq_sum_ite {m : ℕ} (i : Fin m) (g : Fin m → ℕ) :
    (∑ j ∈ Finset.Ioi i, g j) = ∑ j : Fin m, if i < j then g j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

private theorem relativePerm_inversionCount_eq_sum_blockDisagreementCount
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) :
    permInversionCount (σ.relativePerm τ) =
      ∑ i : ι, ∑ j : ι, familyBlockDisagreementCount σ τ i j := by
  classical
  unfold permInversionCount
  simp_rw [sum_Ioi_eq_sum_ite]
  rw [← Equiv.sum_comp σ.slotEquiv, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Equiv.sum_comp σ.slotEquiv, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold familyBlockDisagreementCount
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [FamilySlotShuffleTo.relativePerm, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem familyBlockDisagreementCount_self
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i : ι) :
    familyBlockDisagreementCount σ τ i i = 0 := by
  classical
  unfold familyBlockDisagreementCount
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases hσ : σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨i, q⟩
  · have hpq : p < q := by
      rcases lt_trichotomy p q with hpq | hpq | hpq
      · exact hpq
      · subst q
        exact absurd hσ (lt_irrefl _)
      · exact absurd (σ.strictMono i hpq) (asymm hσ)
    have hτ := τ.strictMono i hpq
    simp [hσ, asymm hτ]
  · simp [hσ]

/-- For two orders of contiguous blocks, only exchanges between odd-sized
blocks affect the relative permutation sign. The rank functions describe the
two block orders; no assumption is needed on ranks of empty blocks. -/
theorem FamilySlotShuffleTo.relativePerm_sign_eq_oddBlockInversions
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (r s : ι → ℕ)
    (hσ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨j, q⟩) ↔ r i < r j)
    (hτ : ∀ i j : ι, i ≠ j → ∀ (p : Fin (size i)) (q : Fin (size j)),
      (τ.slotEquiv ⟨i, p⟩ < τ.slotEquiv ⟨j, q⟩) ↔ s i < s j) :
    Equiv.Perm.sign (σ.relativePerm τ) =
      (-1 : ℤˣ) ^ (∑ i : ι, ∑ j : ι,
        if r i < r j ∧ s j < s i then (size i % 2) * (size j % 2) else 0) := by
  classical
  rw [sign_eq_neg_one_pow_permInversionCount,
    relativePerm_inversionCount_eq_sum_blockDisagreementCount]
  apply pow_eq_of_mod_two_eq (by decide)
  change Nat.ModEq 2 _ _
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
      (familyBlockDisagreementCount σ τ i j +
        familyBlockDisagreementCount σ τ j i)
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
  have hsum :
      Nat.ModEq 2
        (∑ p : Fin (size i), ∑ q : Fin (size j),
          ((if σ.slotEquiv ⟨i, p⟩ < σ.slotEquiv ⟨j, q⟩ then
              if τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩ then 1 else 0
            else 0) +
          (if σ.slotEquiv ⟨j, q⟩ < σ.slotEquiv ⟨i, p⟩ then
              if τ.slotEquiv ⟨i, p⟩ < τ.slotEquiv ⟨j, q⟩ then 1 else 0
            else 0)))
        (∑ p : Fin (size i), ∑ q : Fin (size j),
          ((if σ.slotEquiv ⟨j, q⟩ < σ.slotEquiv ⟨i, p⟩ then 1 else 0) +
          (if τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩ then 1 else 0))) := by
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
  simpa only [Finset.sum_add_distrib] using hsum

private theorem relativePerm_inversionCount_mod_two
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    Nat.ModEq 2
      (permInversionCount (σ.relativePerm τ))
      (σ.orderedBlockInversionCount blockOrder +
        τ.orderedBlockInversionCount blockOrder) := by
  classical
  rw [relativePerm_inversionCount_eq_sum_blockDisagreementCount]
  let rel := familyBlockDisagreementCount σ τ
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
    finset_sum_offDiag_modEq_of_pair_add_modEq
      2 (Finset.univ : Finset ι) rel selected
      (fun i _ j _ hij => by
        by_cases hlt : blockOrder i < blockOrder j
        · have hnot : ¬ blockOrder j < blockOrder i := asymm hlt
          simpa [selected, hlt, hnot, add_zero] using
            familyBlockDisagreementCount_add_swap_mod_two σ τ i j hij
        · have hgt : blockOrder j < blockOrder i := by
            have hne : blockOrder i ≠ blockOrder j := by
              intro h
              exact hij (blockOrder.injective h)
            exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          have hnot : ¬ blockOrder i < blockOrder j := hlt
          simpa [selected, hnot, hgt, zero_add, add_comm] using
            familyBlockDisagreementCount_add_swap_mod_two σ τ j i hij.symm)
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

theorem FamilySlotShuffleTo.relativePerm_sign_eq_orderedBlockInversionCount_add
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) :
    Equiv.Perm.sign (σ.relativePerm τ) =
      (-1 : ℤˣ) ^
        (σ.orderedBlockInversionCount blockOrder +
          τ.orderedBlockInversionCount blockOrder) := by
  rw [sign_eq_neg_one_pow_permInversionCount]
  exact pow_eq_of_mod_two_eq (by decide)
    (relativePerm_inversionCount_mod_two σ τ blockOrder)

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
  have hrelative : s.relativePerm t = fixed.symm.trans mixed := by
    apply Equiv.ext
    intro p
    change mixed ((binaryBlockTagEquiv m n)
      ((binaryBlockTagEquiv m n).symm (fixed.symm p))) =
        mixed (fixed.symm p)
    simp
  have hsign :=
    FamilySlotShuffleTo.relativePerm_sign_eq_orderedBlockInversionCount_add
      s t binaryBlockOrder
  rw [hrelative,
    binaryBlockShuffle_orderedBlockInversionCount fixed hfixedLeft hfixedRight,
    binaryBlockShuffle_orderedBlockInversionCount mixed hmixedLeft hmixedRight] at hsign
  exact hsign

end Combinatorics
