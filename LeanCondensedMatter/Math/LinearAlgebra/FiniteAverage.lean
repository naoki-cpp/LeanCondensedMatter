import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap

set_option linter.style.header false

/-!
# Finite weighted averages

The linear weighted sum and its normalized bilinear decomposition are independent
of Hamiltonians, operator multiplication and positivity of the weights. A linear
functional also suffices to contract a supplied fourth-moment identity against finite site weights.
-/

namespace LinearMap

open scoped BigOperators

noncomputable section

section ScalarWeights

variable {R Ω : Type*} [CommSemiring R] [Fintype Ω] (w : Ω → R)

/-- A finite scalar-weighted sum of module-valued families. -/
noncomputable def finiteWeightedSum {E : Type*} [AddCommMonoid E] [Module R E] :
    (Ω → E) →ₗ[R] E where
  toFun response := ∑ ω, w ω • response ω
  map_add' left right := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c response := by simp [Finset.smul_sum, smul_smul, mul_comm]

theorem finiteWeightedSum_apply {E : Type*} [AddCommMonoid E] [Module R E]
    (response : Ω → E) : finiteWeightedSum w response = ∑ ω, w ω • response ω := rfl

/-- Every linear map commutes with a finite weighted sum. -/
theorem map_finiteWeightedSum {E F : Type*}
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    (f : E →ₗ[R] F) (response : Ω → E) :
    f (finiteWeightedSum w response) = finiteWeightedSum w (fun ω => f (response ω)) := by
  simp only [finiteWeightedSum_apply, map_sum, map_smul]

/-- Normalization makes the finite weighted sum fix constant families. -/
theorem finiteWeightedSum_const {E : Type*} [AddCommMonoid E] [Module R E] (hweight : ∑ ω, w ω = 1) (value : E) :
    finiteWeightedSum w (fun _ => value) = value := by
  rw [finiteWeightedSum_apply, ← Finset.sum_smul, hweight, one_smul]

/-- A normalized finite average of a bilinear pairing decomposes into the pairing of
the means and the pairing of the centered fluctuations. The modules need no norm,
multiplication, or inner product. -/
theorem finiteWeightedSum_bilinear_eq_mean_add_centered {E F G : Type*}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]
    (hweight : ∑ ω, w ω = 1)
    (B : E →ₗ[R] F →ₗ[R] G) (left : Ω → E) (right : Ω → F) :
    finiteWeightedSum w (fun ω => B (left ω) (right ω)) =
      B (finiteWeightedSum w left) (finiteWeightedSum w right) +
        finiteWeightedSum w (fun ω =>
          B (left ω - finiteWeightedSum w left) (right ω - finiteWeightedSum w right)) := by
  let x := finiteWeightedSum w left
  let y := finiteWeightedSum w right
  let dx : Ω → E := left - fun _ => x
  have hcenter :
      (fun ω => B (left ω - x) (right ω - y)) =
        (fun ω => B (left ω) (right ω)) - (fun ω => B x (right ω)) -
          (fun ω => B.flip y (dx ω)) := by
    funext ω
    simp only [dx, Pi.sub_apply, flip_apply, map_sub, LinearMap.sub_apply]
  rw [hcenter, map_sub, map_sub, ← map_finiteWeightedSum w (B x) right,
    ← map_finiteWeightedSum w (B.flip y) dx]
  simp only [dx, map_sub, finiteWeightedSum_const w hweight, x, y, sub_self, map_zero,
    sub_zero, add_sub_cancel]

/-- Selection rule for a weighted sum. If a weight-preserving permutation intertwines
two distinct scalars on the entries, cancellation forces the sum to vanish. -/
theorem finiteWeightedSum_eq_zero_of_equiv [IsCancelMulZero R]
    (σ : Ω ≃ Ω) (hw : ∀ ω, w (σ ω) = w ω) (x : Ω → R)
    {a b : R} (hab : a ≠ b) (hx : ∀ ω, a * x (σ ω) = b * x ω) :
    finiteWeightedSum w x = 0 := by
  rw [finiteWeightedSum_apply]
  by_contra h
  apply hab
  apply mul_right_cancel₀ h
  calc
    _ = a * ∑ ω, w (σ ω) • x (σ ω) := by
      exact congrArg (a * ·) (Equiv.sum_comp σ (fun ω => w ω • x ω)).symm
    _ = _ := by
      simp only [Finset.mul_sum, hw, smul_eq_mul]
      exact Finset.sum_congr rfl fun ω _ => by
        rw [mul_left_comm a, hx, mul_left_comm b]

end ScalarWeights

/-- Evaluate an ordered fourth moment with diagonal pair moments. Of the three
Isserlis contractions, only `(13)(24)` identifies the two opposite pairs in the
crossed term. The fourth-moment formula is an explicit assumption, not a
consequence of a diagonal second moment. See
[Isserlis, p. 134, Eq. (1)](https://zenodo.org/records/1431593/files/article.pdf#page=1). -/
theorem map_fourth_moment_sum_of_wick {R Ω S : Type*} [CommSemiring R]
    [Fintype S] [DecidableEq S] (L : (Ω → R) →ₗ[R] R) (u : Ω → S → R)
    (C : S → S → R) (v : S → R) (hpair : ∀ a b, C a b = if b = a then v a else 0)
    (hfour : ∀ a b c d, L (fun ω => u ω a * u ω b * u ω c * u ω d) =
      C a b * C c d + C a c * C b d + C a d * C b c) (W : S → S → S → S → R) :
    L (fun ω => ∑ a, ∑ b, ∑ c, ∑ d, (u ω a * u ω b * u ω c * u ω d) * W a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
      ∑ a, ∑ b, (v a * v b) * W a b a b := by
  let m := fun a b c d ω => u ω a * u ω b * u ω c * u ω d
  have term (a b c d : S) :
      L (W a b c d • m a b c d) = (C a b * C c d + C a d * C b c) * W a b c d +
        C a c * C b d * W a b c d := by
    rw [map_smul, smul_eq_mul, mul_comm, hfour]
    simp only [add_mul, add_right_comm]
  have crossTerm (a b c d : S) : C a c * C b d * W a b c d =
      if d = b then if c = a then (v a * v b) * W a b a b else 0 else 0 := by
    by_cases hc : c = a <;> by_cases hd : d = b <;> simp [hc, hd, hpair]
  calc
    _ = L (∑ a, ∑ b, ∑ c, ∑ d, W a b c d • m a b c d) :=
      congrArg L (funext fun ω => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m, mul_comm])
    _ = _ := by simp only [map_sum, term, Finset.sum_add_distrib, crossTerm, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

/-- A finite real-weighted sum of complex-module-valued families. -/
noncomputable def finiteWeightedAverage {E : Type*} [AddCommMonoid E] [Module ℂ E] :
    (Ω → E) →ₗ[ℂ] E :=
  finiteWeightedSum (fun ω => (w ω : ℂ))

/-- Normalized real weights fix constant families. -/
theorem finiteWeightedAverage_const {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (hsum : ∑ ω, w ω = 1) (value : E) :
    finiteWeightedAverage w (fun _ => value) = value :=
  finiteWeightedSum_const _ (by
    change ∑ ω, Complex.ofRealHom (w ω) = 1
    rw [← map_sum, hsum, map_one]) value

/-- A finite real-weighted average commutes with a compatible star operation. -/
theorem finiteWeightedAverage_star {E : Type*}
    [AddCommMonoid E] [Module ℂ E] [StarAddMonoid E] [StarModule ℂ E]
    (response : Ω → E) :
    finiteWeightedAverage w (fun ω => star (response ω)) =
      star (finiteWeightedAverage w response) := by
  simp [finiteWeightedAverage, finiteWeightedSum_apply, star_sum]

end

end LinearMap
