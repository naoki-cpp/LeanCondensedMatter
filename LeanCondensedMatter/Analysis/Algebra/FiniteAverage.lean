import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Finite weighted averages

The linear weighted sum and its normalized bilinear decomposition are independent
of Hamiltonians, operator multiplication and positivity of the weights.
-/

namespace LinearMap

open scoped BigOperators

noncomputable section

section ScalarWeights

variable {R Ω : Type*} [CommRing R] [Fintype Ω] (w : Ω → R)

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
  change f (∑ ω, w ω • response ω) =
    ∑ ω, w ω • f (response ω)
  simp only [map_sum, map_smul]

/-- Normalization makes the finite weighted sum fix constant families. -/
theorem finiteWeightedSum_const {E : Type*} [AddCommMonoid E] [Module R E] (hweight : ∑ ω, w ω = 1) (value : E) :
    finiteWeightedSum w (fun _ => value) = value := by
  change (∑ ω, w ω • value) = value
  rw [← Finset.sum_smul]
  rw [hweight, one_smul]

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
  have hright : finiteWeightedSum w (fun ω => B (left ω) y) = B x y :=
    (map_finiteWeightedSum w (B.flip y) left).symm
  have hleft : finiteWeightedSum w (fun ω => B x (right ω)) = B x y :=
    (map_finiteWeightedSum w (B x) right).symm
  have hcenter :
      (fun ω => B (left ω - x) (right ω - y)) =
        (fun ω => B (left ω) (right ω)) - (fun ω => B (left ω) y) -
          (fun ω => B x (right ω)) + (fun _ => B x y) := by
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, LinearMap.sub_apply]
    abel
  change finiteWeightedSum w (fun ω => B (left ω) (right ω)) =
    B x y + finiteWeightedSum w (fun ω => B (left ω - x) (right ω - y))
  rw [hcenter, map_add, map_sub, map_sub, hright, hleft, finiteWeightedSum_const w hweight]
  abel

end ScalarWeights

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

/-- A finite real-weighted sum of complex-module-valued families. -/
noncomputable def finiteWeightedAverage {E : Type*} [AddCommMonoid E] [Module ℂ E] :
    (Ω → E) →ₗ[ℂ] E :=
  finiteWeightedSum (fun ω => (w ω : ℂ))

/-- A finite real-weighted average commutes with a compatible star operation. -/
theorem finiteWeightedAverage_star {E : Type*}
    [AddCommMonoid E] [Module ℂ E] [StarAddMonoid E] [StarModule ℂ E]
    (response : Ω → E) :
    finiteWeightedAverage w (fun ω => star (response ω)) =
      star (finiteWeightedAverage w response) := by
  change (∑ ω, (w ω : ℂ) • star (response ω)) =
    star (∑ ω, (w ω : ℂ) • response ω)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp

/-- A pointwise norm bound passes to a nonnegative weighted finite sum.
Normalization of the weights is not needed. -/
theorem norm_finiteWeightedAverage_le_sum_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hw : ∀ ω, 0 ≤ w ω) (response : Ω → E) (bound : Ω → ℝ)
    (hpoint : ∀ ω, ‖response ω‖ ≤ bound ω) :
    ‖finiteWeightedAverage w response‖ ≤ ∑ ω, w ω * bound ω := by
  calc
    ‖finiteWeightedAverage w response‖ =
        ‖∑ ω, (w ω : ℂ) • response ω‖ := rfl
    _ ≤ ∑ ω, ‖(w ω : ℂ) • response ω‖ := norm_sum_le _ _
    _ = ∑ ω, w ω * ‖response ω‖ := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw ω)]
    _ ≤ ∑ ω, w ω * bound ω :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw ω)

/-- A normalized nonnegative finite weighted average preserves uniform norm bounds. -/
theorem norm_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (response : Ω → E) (bound : ℝ) (hpoint : ∀ ω, ‖response ω‖ ≤ bound) :
    ‖finiteWeightedAverage w response‖ ≤ bound := by
  calc
    _ ≤ ∑ ω, w ω * bound :=
      norm_finiteWeightedAverage_le_sum_of_forall w hw response (fun _ => bound) hpoint
    _ = bound := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A normalized average preserves a uniform distance bound from a fixed center. -/
theorem norm_finiteWeightedAverage_sub_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (response : Ω → E) (center : E) (bound : ℝ)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) :
    ‖finiteWeightedAverage w response - center‖ ≤ bound := by
  have hcomplex : (∑ ω, (w ω : ℂ)) = 1 := by
    simpa using congrArg (fun x : ℝ => (x : ℂ)) hsum
  have hconst : finiteWeightedAverage w (fun _ => center) = center :=
    finiteWeightedSum_const (fun ω => (w ω : ℂ)) hcomplex center
  have hshift : finiteWeightedAverage w response - center =
      finiteWeightedAverage w (fun ω => response ω - center) := by
    calc
      _ = finiteWeightedAverage w response - finiteWeightedAverage w (fun _ => center) := by
        rw [hconst]
      _ = _ := (map_sub (finiteWeightedAverage w) response (fun _ => center)).symm
  rw [hshift]
  exact norm_finiteWeightedAverage_le_of_forall w hw hsum _ _ hpoint

/-- Centering a family within a uniform ball increases its norm bound by at most a factor two. -/
theorem norm_sub_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (response : Ω → E) (center : E) (bound : ℝ)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) (ω : Ω) :
    ‖response ω - finiteWeightedAverage w response‖ ≤ 2 * bound := by
  rw [show response ω - finiteWeightedAverage w response =
    (response ω - center) - (finiteWeightedAverage w response - center) by abel, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hpoint ω)
    (norm_finiteWeightedAverage_sub_le_of_forall w hw hsum response center bound hpoint))

end

end LinearMap
