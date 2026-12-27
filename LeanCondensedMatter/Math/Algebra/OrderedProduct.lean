import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false

/-! # Cyclicity and bounds for ordered products -/

/-- Adjacent inverse factors cancel, and cyclicity removes the outer pair. -/
theorem List.map_prod_conjugate_of_cyclic {A E : Type*} [Monoid A] (τ : A → E)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (u v : A) (hvu : v * u = 1) (l : List A) :
    τ (l.map (fun a => u * a * v)).prod = τ l.prod := by
  have aux (t : List A) : (t.map (fun a => u * a * v)).prod * u = u * t.prod := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [map_cons, prod_cons, prod_cons, mul_assoc, ih, mul_assoc, ← mul_assoc v u, hvu, one_mul, mul_assoc]
  cases l with
  | nil => rfl
  | cons a l =>
    rw [map_cons, prod_cons, prod_cons, hτ, ← mul_assoc, ← mul_assoc, aux,
      mul_assoc u, hτ, ← mul_assoc v u, hvu, one_mul, hτ]

/-- A bound on a functional extends to every nonempty ordered product.
No normalization of the unit is required. -/
theorem List.norm_map_prod_le_of_bound {A E : Type*} [SeminormedRing A]
    [SeminormedAddCommGroup E] (τ : A → E) {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ a, ‖τ a‖ ≤ C * ‖a‖) (a : A) (l : List A) :
    ‖τ (a :: l).prod‖ ≤ C * ((a :: l).map norm).prod := by
  apply (hτ _).trans
  apply mul_le_mul_of_nonneg_left _ hC
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [prod_cons, map_cons, prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih b) (norm_nonneg _))
