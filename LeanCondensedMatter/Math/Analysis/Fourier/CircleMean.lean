import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-! # Normalized full-period means -/

namespace AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval

/-- Normalized mean over one full circle. -/
def circleMean (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

/-- Scalar multiplication commutes with the normalized circle mean. -/
theorem circleMean_const_mul (a : ℝ) (f : ℝ → ℝ) :
    circleMean (fun θ => a * f θ) = a * circleMean f := by
  rw [circleMean, intervalIntegral.integral_const_mul, mul_div_assoc, ← circleMean]

/-- The normalized full-period mean of a periodic profile is invariant under translation. -/
theorem circleMean_comp_add_right {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    circleMean (fun θ => f (θ + a)) = circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) a]
  simp only [zero_add, hf.intervalIntegral_add_eq a 0]

/-- The difference of a periodic profile and its translate has zero mean. -/
theorem circleMean_translate_sub_eq_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    circleMean (fun θ => f (θ + a) - f θ) = 0 := by
  have hshift : Continuous (fun θ => f (θ + a)) := by fun_prop
  rw [circleMean, intervalIntegral.integral_sub (hshift.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), sub_div, ← circleMean, ← circleMean,
    circleMean_comp_add_right hp, sub_self]

/-- The normalized circle mean commutes with real linear combinations of
profiles integrable on the integration interval. -/
theorem circleMean_linearCombination (a b : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    circleMean (fun θ => a * f θ + b * g θ) = a * circleMean f + b * circleMean g := by
  simp only [circleMean, intervalIntegral.integral_add (hf.const_mul a) (hg.const_mul b),
    intervalIntegral.integral_const_mul, add_div, mul_div_assoc]

/-- Circle averages preserve pointwise inequalities. -/
theorem circleMean_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    (h : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), f θ ≤ g θ) : circleMean f ≤ circleMean g := by
  unfold circleMean
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by positivity) hf hg h) (by positivity)

/-- Iterated circle averages of a continuous function commute. -/
theorem circleMean_swap (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    circleMean (fun x => circleMean (F x)) =
      circleMean (fun y => circleMean (fun x => F x y)) := by
  unfold circleMean
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have h₀ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h := hF.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)))
  have hs : Set.uIoc 0 (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) := by
    rw [Set.uIoc_of_le h₀]
    exact Set.Ioc_subset_Icc_self
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi)
    (h.mono_set (Set.prod_mono hs hs))]

end
end AngularHarmonics
