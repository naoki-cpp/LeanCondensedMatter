import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Interval averages, periodic translations and iterated averages -/

open MeasureTheory

/-- Averaging over a nondegenerate interval fixes constants. -/
theorem intervalAverage_const {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    (⨍ _ in a..b, c) = c :=
  setAverage_const (by simpa using sub_ne_zero.mpr (Ne.symm hab)) (by simp) c

/-- Averaging preserves inequalities on the interval, for distinct endpoints in either order. -/
theorem intervalAverage_mono {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≠ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.uIoc a b, f x ≤ g x) :
    (⨍ x in a..b, f x) ≤ (⨍ x in a..b, g x) := by
  have _hfinite : volume (Set.uIoc a b) ≠ ⊤ := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  have _hm : volume.real (Set.uIoc a b) ≠ 0 := by
    simp [Measure.real, Real.volume_uIoc, sub_ne_zero.mpr hab.symm]
  have _hi := hf.def'
  have _hj := hg.def'
  simp only [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hf.def' hg.def' measurableSet_uIoc h) (by positivity)

/-- Translation preserves the average over a period. -/
theorem Function.Periodic.intervalAverage_comp_add_right {T : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f T) (_hc : Continuous f) (hT : 0 ≠ T) (a : ℝ) :
    (⨍ x in (0 : ℝ)..T, f (x + a)) = (⨍ x in (0 : ℝ)..T, f x) := by
  have _ht := sub_ne_zero.mpr hT.symm
  simp only [interval_average_eq_div, sub_zero]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T a]
  simp only [zero_add, hf.intervalIntegral_add_eq a 0]

/-- A periodic increment has zero average over one period. -/
theorem Function.Periodic.intervalAverage_translate_sub_eq_zero {T : ℝ} {f : ℝ → ℝ}
    (hp : Function.Periodic f T) (hf : Continuous f) (hT : 0 ≠ T) (a : ℝ) :
    (⨍ x in (0 : ℝ)..T, f (x + a) - f x) = 0 := by
  rw [setAverage_fun_sub (f := fun x => f (x + a))
    (Continuous.integrableOn_uIoc (by fun_prop)) hf.integrableOn_uIoc,
    hp.intervalAverage_comp_add_right hf hT, sub_self]

/-- Iterated averages of a continuous function commute on any rectangle. -/
theorem intervalAverage_swap {a b c d : ℝ} (F : ℝ → ℝ → ℝ)
    (hab : a ≠ b) (hcd : c ≠ d) (hF : Continuous (Function.uncurry F)) :
    (⨍ x in a..b, ⨍ y in c..d, F x y) = (⨍ y in c..d, ⨍ x in a..b, F x y) := by
  have _h₁ := sub_ne_zero.mpr (Ne.symm hab)
  have _h₂ := sub_ne_zero.mpr (Ne.symm hcd)
  simp_rw [interval_average_eq_div, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have h := hF.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_uIcc.prod isCompact_uIcc :
      IsCompact (Set.uIcc a b ×ˢ Set.uIcc c d))
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) (a := a) (b := b) (c := c) (d := d)
    (h.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)), mul_right_comm]
