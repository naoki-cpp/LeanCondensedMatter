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

/-- A sum over pairs of indices reduces to its diagonal blocks when the summand
vanishes between distinct blocks. The equivalence specifies the block coordinates. -/
theorem sum_prod_eq_sum_diagonal_blocks {κ ι α M : Type*}
    [Fintype κ] [Fintype ι] [Fintype α] [AddCommMonoid M]
    (e : κ × ι ≃ α) (f : α → α → M)
    (h : ∀ k l, l ≠ k → ∀ i j, f (e (k, i)) (e (l, j)) = 0) :
    (∑ p : α × α, f p.1 p.2) = ∑ k, ∑ i, ∑ j, f (e (k, i)) (e (k, j)) := by
  rw [← Equiv.sum_comp (e.prodCongr e)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  exact Fintype.sum_eq_single k fun l hl => Finset.sum_eq_zero fun j _ => h k l hl i j

/-- A sum constant on each dependent fiber is divisible by every common divisor of the
fiber cardinalities. Empty fibers are allowed. -/
theorem dvd_sum_equiv_sigma_of_dvd_card {α β : Type*} {γ : β → Type*}
    [Fintype α] [Finite β] [∀ v, Fintype (γ v)]
    (e : (Σ v : β, γ v) ≃ α) (f : α → ℕ)
    (hconst : ∀ v (x y : γ v), f (e ⟨v, x⟩) = f (e ⟨v, y⟩))
    {d : ℕ} (hcard : ∀ v, d ∣ card (γ v)) :
    d ∣ ∑ x : α, f x := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.dvd_sum fun v _ => ?_
  by_cases h : Nonempty (γ v)
  · let q := Classical.choice h
    have hsum : (∑ j : γ v, f (e ⟨v, j⟩)) =
        ∑ _ : γ v, f (e ⟨v, q⟩) :=
      Finset.sum_congr rfl fun j _ => hconst v j q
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

end Combinatorics
