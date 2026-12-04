import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Norm estimates for finite weighted averages

Nonnegative weights preserve pointwise norm bounds, and normalized weights preserve
uniform distance bounds. The underlying linear and bilinear identities belong to linear algebra.
-/

namespace LinearMap

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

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
  have h := norm_finiteWeightedAverage_le_of_forall w hw hsum
    (fun ω => response ω - center) bound hpoint
  change ‖finiteWeightedAverage w (response - fun _ => center)‖ ≤ bound at h
  rwa [map_sub, finiteWeightedAverage_const w hsum] at h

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
