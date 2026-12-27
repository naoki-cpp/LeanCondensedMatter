import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-! # Ordered products under linear functionals

The product uses the order on Fin n. Cyclicity is needed only for conjugation.
-/

/-- Telescoping changes one argument at a time, preserving the order of all slots. -/
theorem MultilinearMap.sub_eq_sum_replace {𝕜 A E : Type*} [CommRing 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [AddCommGroup E] [Module 𝕜 E] {n : ℕ}
    (F : (Fin n → A) →ₘₗ[𝕜] E) (x y : Fin n → A) :
    F x - F y = ∑ k ∈ Finset.range n, F (fun i =>
      if i.val < k then x i else if i.val = k then x i - y i else y i) := by
  let z (k : ℕ) (i : Fin n) := if i.val < k then x i else y i
  have hn : z n = x := funext fun i => ite_eq_left i.isLt
  have hz : z 0 = y := funext fun i => ite_eq_right (Nat.not_lt_zero _)
  have h := Finset.sum_range_sub (fun k => F (z k)) n
  rw [hn, hz] at h
  refine h.symm.trans (Finset.sum_congr rfl ?_)
  intro k hk
  let j : Fin n := ⟨k, Finset.mem_range.mp hk⟩
  have step : z (k+1) = Function.update (z k) j (x j) := by
    funext i
    by_cases he : i = j
    · subst i
      simp [z, j]
    rw [Function.update_of_ne he]
    have hne : i.val ≠ k := fun h => he (Fin.ext h)
    simp only [z, show (i.val < k + 1) = (i.val < k) by apply propext; omega]
  rw [step, sub_eq_iff_eq_add]
  have add := F.map_update_add (z k) j (x j - y j) (y j)
  have hy : Function.update (z k) j (y j) = z k := by
    have hj : y j = z k j := by simp [z, j]
    rw [hj, Function.update_eq_self]
  rw [sub_add_cancel, hy] at add
  rw [add]
  congr 2
  funext i
  by_cases he : i = j
  · subst i
    simp [j]
  rw [Function.update_of_ne he]
  simp [z, show i.val ≠ k from fun h => he (Fin.ext h)]

/-- Scaling the slots of an ordered product multiplies its image by the
product of the scalars, even for noncommuting factors. -/
theorem LinearMap.map_smul_orderedProduct {𝕜 A E : Type*} [CommSemiring 𝕜]
    [Semiring A] [Algebra 𝕜 A] [AddCommMonoid E] [Module 𝕜 E]
    (τ : A →ₗ[𝕜] E) {n : ℕ} (c : Fin n → 𝕜) (x : Fin n → A) :
    τ (List.ofFn (fun i => c i • x i)).prod = (∏ i, c i) • τ (List.ofFn x).prod := by
  exact (τ.compMultilinearMap (MultilinearMap.mkPiAlgebraFin 𝕜 n A)).map_smul_univ c x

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
