import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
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

/-- Finite weighted averaging commutes with a limit of its individual summands.
The weights need not be positive or sum to one. -/
theorem tendsto_finiteWeightedAverage {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} {f : Ω → ι → E} {a : Ω → E}
    (hf : ∀ ω, Filter.Tendsto (f ω) l (nhds (a ω))) :
    Filter.Tendsto (fun t => finiteWeightedAverage w (fun ω => f ω t)) l
      (nhds (finiteWeightedAverage w a)) := by
  simp only [finiteWeightedAverage, finiteWeightedSum_apply]
  exact tendsto_finsetSum _ fun ω _ => tendsto_const_nhds.smul (hf ω)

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

/-- Weighted squared distances decompose into the variance and the squared distance
from the mean to the chosen center. Normalization, not positivity, is needed. -/
theorem sum_mul_norm_sub_finiteWeightedAverage_sq_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hsum : ∑ ω, w ω = 1) (response : Ω → E) (center : E) :
    (∑ ω, w ω * ‖response ω - finiteWeightedAverage w response‖ ^ 2) +
      ‖finiteWeightedAverage w response - center‖ ^ 2 =
      ∑ ω, w ω * ‖response ω - center‖ ^ 2 := by
  let μ := finiteWeightedAverage w response
  let d := fun ω => response ω - μ
  have hzero : ∑ ω, (w ω : ℂ) • d ω = 0 := by
    change finiteWeightedAverage w (response - fun _ => μ) = 0
    rw [map_sub, finiteWeightedAverage_const w hsum, sub_self]
  have hcross : ∑ ω, w ω * (inner ℂ (μ - center) (d ω)).re = 0 := by
    simpa only [inner_sum, inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_zero_right, Complex.zero_re] using
      congrArg (fun x => (inner ℂ (μ - center) x).re) hzero
  have hmean : ∑ ω, w ω * ‖μ - center‖ ^ 2 = ‖μ - center‖ ^ 2 := by
    rw [← Finset.sum_mul, hsum, one_mul]
  calc
    _ = ∑ ω, w ω * (‖μ - center‖ ^ 2 + 2 * (inner ℂ (μ - center) (d ω)).re +
        ‖d ω‖ ^ 2) := by
      change (∑ ω, w ω * ‖d ω‖ ^ 2) + ‖μ - center‖ ^ 2 = _
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : ℝ),
        ← Finset.mul_sum, hcross, hmean, mul_zero, add_zero]
      exact add_comm _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [show response ω - center = μ - center + d ω by unfold d; abel,
        norm_add_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]

/-- In a complex inner product space the mean distance from the mean is at most
the radius of any enclosing ball. Individual centered distances can be larger. -/
theorem sum_norm_sub_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (response : Ω → E) (center : E) (bound : ℝ) (hbound : 0 ≤ bound)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) :
    ∑ ω, w ω * ‖response ω - finiteWeightedAverage w response‖ ≤ bound := by
  apply le_of_sq_le_sq _ hbound
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun ω _ => hw ω) (g := fun ω => w ω * ‖response ω - finiteWeightedAverage w response‖ ^ 2)
    (fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)) (fun ω _ => ?_)).trans ?_
  · rw [mul_pow, sq (w ω), mul_assoc]
  rw [hsum, one_mul]
  calc
    _ ≤ (∑ ω, w ω * ‖response ω - finiteWeightedAverage w response‖ ^ 2) +
        ‖finiteWeightedAverage w response - center‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ ω, w ω * ‖response ω - center‖ ^ 2 :=
      sum_mul_norm_sub_finiteWeightedAverage_sq_add w hsum response center
    _ ≤ ∑ ω, w ω * bound ^ 2 := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpoint ω) 2) (hw ω)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end

end LinearMap
