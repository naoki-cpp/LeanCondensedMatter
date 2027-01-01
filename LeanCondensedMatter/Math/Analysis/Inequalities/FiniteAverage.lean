import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Analysis of finite weighted averages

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

/-- Finite weighted averaging preserves continuity, without normalization or positivity. -/
theorem continuous_finiteWeightedAverage {ι E : Type*} [TopologicalSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Ω → ι → E)
    (hf : ∀ ω, Continuous (f ω)) :
    Continuous (fun t => finiteWeightedAverage w (fun ω => f ω t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    tendsto_finiteWeightedAverage w (a := fun ω => f ω t) (fun ω => (hf ω).continuousAt)

open MeasureTheory
open scoped Interval

/-- Integration commutes with a finite weighted average for any measure and signed weights. -/
theorem integral_finiteWeightedAverage {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : Ω → α → E) (hf : ∀ ω, Integrable (f ω) μ) :
    Integrable (fun t => finiteWeightedAverage w (fun ω => f ω t)) μ ∧
      (∫ t, finiteWeightedAverage w (fun ω => f ω t) ∂μ) =
        finiteWeightedAverage w (fun ω => ∫ t, f ω t ∂μ) := by
  have hg : ∀ ω ∈ (Finset.univ : Finset Ω), Integrable (fun t => (w ω : ℂ) • f ω t) μ :=
    fun ω _ => (hf ω).smul (w ω : ℂ)
  have hsum := integrable_finsetSum Finset.univ hg
  refine ⟨hsum, ?_⟩
  simp only [finiteWeightedAverage, finiteWeightedSum_apply, integral_finsetSum Finset.univ hg]
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact ((w ω : ℂ) • ContinuousLinearMap.id ℂ E).integral_comp_comm (hf ω)

/-- Interval integration commutes with finite weighted averages of integrable histories.
The weights may have either sign and the endpoints may be in either order. -/
theorem intervalIntegral_finiteWeightedAverage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (f : Ω → ℝ → E) (hf : ∀ ω, IntervalIntegrable (f ω) volume a b) :
    IntervalIntegrable (fun t => finiteWeightedAverage w (fun ω => f ω t)) volume a b ∧
      (∫ t in a..b, finiteWeightedAverage w (fun ω => f ω t)) =
        finiteWeightedAverage w (fun ω => ∫ t in a..b, f ω t) := by
  have hf₁ (ω) : Integrable (f ω) (volume.restrict (Set.Ioc a b)) := (hf ω).1
  have hf₂ (ω) : Integrable (f ω) (volume.restrict (Set.Ioc b a)) := (hf ω).2
  have hab := integral_finiteWeightedAverage w f hf₁
  have hba := integral_finiteWeightedAverage w f hf₂
  refine ⟨⟨hab.1, hba.1⟩, (congrArg₂ (· - ·) hab.2 hba.2).trans ?_⟩
  exact (map_sub (finiteWeightedAverage w) (fun ω => ∫ t in Set.Ioc a b, f ω t)
    (fun ω => ∫ t in Set.Ioc b a, f ω t)).symm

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

/-- Weighted squared distances decompose into the variance and the squared distance
from the mean to the chosen center. Normalization, not positivity, is needed. -/
theorem sum_mul_norm_sub_finiteWeightedAverage_sq_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hsum : ∑ ω, w ω = 1) (response : Ω → E) (center : E) :
    (∑ ω, w ω * ‖response ω - finiteWeightedAverage w response‖ ^ 2) +
      ‖finiteWeightedAverage w response - center‖ ^ 2 =
      ∑ ω, w ω * ‖response ω - center‖ ^ 2 := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let d : Ω → E := response - fun _ => center
  have hmean : finiteWeightedSum w d = finiteWeightedAverage w response - center := by
    rw [show d = response - fun _ => center from rfl, map_sub, finiteWeightedSum_const w hsum]
    rfl
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := innerₛₗ ℝ
  have hsq (x : E) : B x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  simpa only [hsq, hmean, d, Pi.sub_apply, sub_sub_sub_cancel_right,
    finiteWeightedSum_apply, smul_eq_mul, add_comm] using
    (finiteWeightedSum_bilinear_eq_mean_add_centered w hsum B d d).symm

end

end LinearMap

namespace Convexity.StdSimplex

open LinearMap

variable {Ω : Type*} [Fintype Ω] (p : StdSimplex ℝ Ω)

/-- A normalized nonnegative finite weighted average preserves uniform norm bounds. -/
theorem norm_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (response : Ω → E) (bound : ℝ) (hpoint : ∀ ω, ‖response ω‖ ≤ bound) :
    ‖finiteWeightedAverage p.weights response‖ ≤ bound := by
  calc
    _ ≤ ∑ ω, p.weights ω * bound :=
      norm_finiteWeightedAverage_le_sum_of_forall p.weights p.nonneg response (fun _ => bound) hpoint
    _ = bound := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- A normalized average preserves a uniform distance bound from a fixed center. -/
theorem norm_finiteWeightedAverage_sub_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (response : Ω → E) (center : E) (bound : ℝ)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) :
    ‖finiteWeightedAverage p.weights response - center‖ ≤ bound := by
  have h := norm_finiteWeightedAverage_le_of_forall p
    (fun ω => response ω - center) bound hpoint
  change ‖finiteWeightedAverage p.weights (response - fun _ => center)‖ ≤ bound at h
  rwa [map_sub, finiteWeightedAverage_const p.weights p.total_of_fintype] at h

/-- Centering a family within a uniform ball increases its norm bound by at most a factor two. -/
theorem norm_sub_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (response : Ω → E) (center : E) (bound : ℝ)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) (ω : Ω) :
    ‖response ω - finiteWeightedAverage p.weights response‖ ≤ 2 * bound := by
  rw [show response ω - finiteWeightedAverage p.weights response =
    (response ω - center) - (finiteWeightedAverage p.weights response - center) by abel, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hpoint ω)
    (norm_finiteWeightedAverage_sub_le_of_forall p response center bound hpoint))

/-- In a complex inner product space the mean distance from the mean is at most
the radius of any enclosing ball. Individual centered distances can be larger. -/
theorem sum_norm_sub_finiteWeightedAverage_le_of_forall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (response : Ω → E) (center : E) (bound : ℝ)
    (hpoint : ∀ ω, ‖response ω - center‖ ≤ bound) :
    ∑ ω, p.weights ω * ‖response ω - finiteWeightedAverage p.weights response‖ ≤ bound := by
  obtain ⟨i⟩ := p.nonempty
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans (hpoint i))
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun ω _ => p.weights_nonneg ω)
    (g := fun ω => p.weights ω * ‖response ω - finiteWeightedAverage p.weights response‖ ^ 2)
    (fun ω _ => mul_nonneg (p.weights_nonneg ω) (sq_nonneg _)) (fun ω _ => ?_)).trans ?_
  · rw [mul_pow, sq (p.weights ω), mul_assoc]
  rw [p.total_of_fintype, one_mul]
  calc
    _ ≤ (∑ ω, p.weights ω * ‖response ω - finiteWeightedAverage p.weights response‖ ^ 2) +
        ‖finiteWeightedAverage p.weights response - center‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ ω, p.weights ω * ‖response ω - center‖ ^ 2 :=
      sum_mul_norm_sub_finiteWeightedAverage_sq_add p.weights p.total_of_fintype response center
    _ ≤ ∑ ω, p.weights ω * bound ^ 2 := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpoint ω) 2) (p.weights_nonneg ω)
    _ = _ := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

end Convexity.StdSimplex
