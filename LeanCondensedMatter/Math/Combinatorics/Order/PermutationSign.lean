import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Permutation signs via finite families of slots

Reindex the inversion count of a finite permutation along any dependent sum of slots.
Neither the local slots nor the family index need an order.
-/

namespace Combinatorics

/-- Changing the source and target coordinates of an equivalence multiplies the signs of
the two coordinate permutations in the relative permutation. -/
theorem sign_relative_equiv_trans {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (fixed : α ≃ β) (localPerm : Equiv.Perm α) (globalPerm : Equiv.Perm β) :
    Equiv.Perm.sign (fixed.symm.trans (localPerm.trans (fixed.trans globalPerm))) =
      Equiv.Perm.sign globalPerm * Equiv.Perm.sign localPerm := by
  change Equiv.Perm.sign (((fixed.symm.trans localPerm).trans fixed).trans globalPerm) = _
  rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_symm_trans_trans]

private theorem ite_lt_eq_neg_one_pow {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (if a < b then (1 : ℤˣ) else -1) = (-1) ^ (if b < a then 1 else 0) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [ite_eq_left h, ite_eq_right (asymm h), pow_zero]
  · exact absurd h hab
  · rw [ite_eq_right (asymm h), ite_eq_left h, pow_one]

private theorem sum_Ioi_eq_sum_ite {m : ℕ} (i : Fin m) (g : Fin m → ℕ) :
    (∑ j ∈ Finset.Ioi i, g j) = ∑ j : Fin m, if i < j then g j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- The inversions of `e.symm.trans f`, grouped by the source blocks of the first and
second element of each inversion. The first element precedes the second in `e` but
follows it in `f`. Diagonal terms count within-block inversions. -/
noncomputable def relativeBlockInversionCount
    {ι : Type*} {F : ι → Type*} [∀ i, Fintype (F i)] {n : ℕ}
    (e f : (Σ i, F i) ≃ Fin n) (i j : ι) : ℕ :=
  ∑ p : F i, ∑ q : F j,
    if e ⟨i, p⟩ < e ⟨j, q⟩ then
      if f ⟨j, q⟩ < f ⟨i, p⟩ then 1 else 0
    else 0

/-- The sign of the relative permutation is `(-1)` to its inversion number,
expressed as a sum over ordered block pairs. -/
theorem sign_relative_eq_pow_relativeBlockInversionCount
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Fintype (F i)] {n : ℕ}
    (e f : (Σ i, F i) ≃ Fin n) :
    Equiv.Perm.sign (e.symm.trans f) = (-1 : ℤˣ) ^
      (∑ i : ι, ∑ j : ι, relativeBlockInversionCount e f i j) := by
  classical
  let π : Equiv.Perm (Fin n) := e.symm.trans f
  change Equiv.Perm.sign π = _
  have hπ (x : Σ i, F i) : π (e x) = f x := by simp [π]
  simp only [relativeBlockInversionCount, ← hπ]
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if π j < π i then 1 else 0) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    exact ite_lt_eq_neg_one_pow (π i) (π j)
      (π.injective.ne (ne_of_lt (Finset.mem_Ioi.mp hj)))
  rw [hsign]
  congr 1
  simp_rw [sum_Ioi_eq_sum_ite]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  exact Finset.sum_comm

/-- If the source enumeration places blocks in increasing order, only diagonal
and strictly upper-triangular block inversion counts contribute to the sign.
No order condition on the target enumeration or local slots is required. -/
theorem sign_relative_eq_pow_orderedFamilyInversions
    {m n : ℕ} {F : Fin m → Type*} [∀ i, Fintype (F i)]
    (e f : (Σ i, F i) ≃ Fin n)
    (h : ∀ i j : Fin m, j < i → ∀ (p : F i) (q : F j),
      ¬ e ⟨i, p⟩ < e ⟨j, q⟩) :
    Equiv.Perm.sign (e.symm.trans f) =
      (-1 : ℤˣ) ^ (∑ i : Fin m, relativeBlockInversionCount e f i i) *
        (-1 : ℤˣ) ^ (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          relativeBlockInversionCount e f i j) := by
  classical
  let d := relativeBlockInversionCount e f
  have hsplit (i : Fin m) : (∑ j : Fin m, d i j) =
      d i i + ∑ j ∈ Finset.Ioi i, d i j := by
    have hIci : (∑ j ∈ Finset.Ici i, d i j) = ∑ j : Fin m, d i j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hji : j < i := by simpa [Finset.mem_Ici, not_le] using hj
      dsimp only [d, relativeBlockInversionCount]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right (h i j hji p q)]
    rw [← hIci, ← Finset.insert_Ioi, Finset.sum_insert (by simp)]
  rw [sign_relative_eq_pow_relativeBlockInversionCount]
  change (-1 : ℤˣ) ^ (∑ i : Fin m, ∑ j : Fin m, d i j) = _
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [pow_add]

end Combinatorics
