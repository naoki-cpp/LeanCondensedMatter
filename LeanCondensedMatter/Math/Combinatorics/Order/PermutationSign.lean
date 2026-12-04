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

/-- The sign of a permutation is minus one raised to the inversion count, reindexed by
any finite family of slots. Only the original and permuted ambient orders are compared. -/
theorem sign_eq_neg_one_pow_sum_familyInversions
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Fintype (F i)] {n : ℕ}
    (e : (Σ i, F i) ≃ Fin n) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^
      (∑ i : ι, ∑ j : ι, ∑ p : F i, ∑ q : F j,
        if e ⟨i, p⟩ < e ⟨j, q⟩ then
          if π (e ⟨j, q⟩) < π (e ⟨i, p⟩) then 1 else 0
        else 0) := by
  classical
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

end Combinatorics
