module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

public section

set_option linter.style.header false

/-!
# Finite-type sums, products, and counting

Finite-type counting and cancellation identities used by combinatorial decompositions.
Antisymmetric double sums vanish when the diagonal vanishes, including in additive groups
with elements of order two.
-/

namespace Fintype

/-- A sum constant on each dependent fiber is divisible by every common divisor of the
fiber cardinalities. Empty fibers are allowed. -/
theorem dvd_sum_equiv_sigma_of_dvd_card {α β : Type*} {γ : β → Type*}
    [Fintype α] [Finite β] [∀ v, Fintype (γ v)]
    (e : α ≃ Σ v : β, γ v) (f : α → ℕ)
    (hconst : ∀ x y, (e x).1 = (e y).1 → f x = f y)
    {d : ℕ} (hcard : ∀ v, d ∣ card (γ v)) :
    d ∣ ∑ x : α, f x := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  refine Finset.dvd_sum fun v _ => ?_
  by_cases h : Nonempty (γ v)
  · let q := Classical.choice h
    have hsum : (∑ j : γ v, f (e.symm ⟨v, j⟩)) =
        ∑ _ : γ v, f (e.symm ⟨v, q⟩) :=
      Finset.sum_congr rfl fun j _ => hconst _ _ (by simp)
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (hcard v) _
  · letI : IsEmpty (γ v) := not_nonempty_iff.mp h
    simp

end Fintype

namespace Combinatorics

/-- An antisymmetric function with zero diagonal has vanishing double sum. -/
theorem sum_antisymmetric_eq_zero {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (f : ι → ι → A) (hanti : ∀ x y, f x y = -f y x)
    (hdiag : ∀ x, f x x = 0) :
    (∑ x : ι, ∑ y : ι, f x y) = 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨x, y⟩
    change f x y + f y x = 0
    rw [hanti x y, neg_add_cancel]
  · rintro ⟨x, y⟩ hne hswap
    have h : y = x := congrArg Prod.fst hswap
    subst y
    exact hne (hdiag x)
  · rintro ⟨x, y⟩
    rfl

/-- A triangular sum indexed by two nonnegative parts can instead be
indexed by their total and the first part. -/
theorem sum_range_sum_range_sub_eq_sum_range_sum_range_total
    {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1), f k m) =
      ∑ s ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (s + 1), f k (s - k) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ'
        (fun k => ∑ m ∈ Finset.range (n + 1 - k + 1), f k m) (n + 1),
        Finset.sum_range_succ'
          (fun s => ∑ k ∈ Finset.range (s + 1), f k (s - k)) (n + 1)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add, Finset.sum_range_one, Nat.zero_sub]
      rw [ih (fun k m => f (k + 1) m)]
      have hrow (s : ℕ) :
          (∑ k ∈ Finset.range (s + 1 + 1), f k (s + 1 - k)) =
            (∑ k ∈ Finset.range (s + 1), f (k + 1) (s - k)) + f 0 (s + 1) := by
        simp only [Finset.sum_range_succ' (fun k => f k (s + 1 - k)) (s + 1),
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      simp_rw [hrow]
      rw [Finset.sum_add_distrib, Finset.sum_range_succ' (f 0) (n + 1)]
      ac_rfl

end Combinatorics
