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

/-- The normalized mean fixes constants. -/
@[simp] theorem circleMean_const (c : ℝ) : circleMean (fun _ => c) = c := by
  rw [circleMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

/-- The mean of an integrable difference is the difference of the means. -/
theorem circleMean_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    circleMean (fun θ => f θ - g θ) = circleMean f - circleMean g := by
  simp only [circleMean, intervalIntegral.integral_sub hf hg, sub_div]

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
  rw [circleMean_sub (f := fun θ => f (θ + a)) (by apply Continuous.intervalIntegrable; fun_prop)
    (hf.intervalIntegrable _ _), circleMean_comp_add_right hp, sub_self]

/-- Circle averages preserve pointwise inequalities. -/
theorem circleMean_mono {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    (h : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), f θ ≤ g θ) : circleMean f ≤ circleMean g := by
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le hf hg h) Real.two_pi_pos.le

/-- Iterated circle averages of a continuous function commute. -/
theorem circleMean_swap (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    circleMean (fun x => circleMean (F x)) =
      circleMean (fun y => circleMean (fun x => F x y)) := by
  unfold circleMean
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have h := hF.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_uIcc.prod isCompact_uIcc :
      IsCompact (Set.uIcc 0 (2 * Real.pi) ×ˢ Set.uIcc 0 (2 * Real.pi)))
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi)
    (h.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]

end
end AngularHarmonics
