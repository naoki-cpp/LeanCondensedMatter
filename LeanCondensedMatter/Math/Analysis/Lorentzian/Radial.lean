import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel

set_option linter.style.header false

/-!
# Cubic radial moments of the Lorentzian spectral kernel

Changing variables to `u = v²p² − A` gives `2v⁴p³ dp = (A + u) du`.
The inverse radial coordinate takes the nonnegative square root. For a continuous
extension below the lower endpoint it is set to zero when `A + u < 0`.
-/

namespace Lorentzian
open scoped Interval

/-- Exact finite-interval substitution with an arbitrary continuous complex radial weight.
The signed width is nonzero; its sign is not absorbed into the measure. -/
theorem integral_radialCubic_mul_spectralKernel
    (v A B pMax : ℝ) (w : ℝ → ℂ) (hw : Continuous w)
    (hv : v ≠ 0) (hpMax : 0 ≤ pMax) (hB : B ≠ 0) :
    ((2 * v ^ 4 : ℝ) : ℂ) * (B : ℂ) *
        ∫ p in (0 : ℝ)..pMax, (p : ℂ) ^ 3 * w p *
          (((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 : ℝ) : ℂ)⁻¹ =
      ∫ u in -A..(v ^ 2 * pMax ^ 2 - A),
        (spectralKernel u B : ℂ) * ((A + u : ℝ) : ℂ) * w (Real.sqrt (max 0 ((A + u) / v ^ 2))) := by
  have hden (p : ℝ) : (((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB)).ne'
  have _hi : IntervalIntegrable (fun p : ℝ => (p : ℂ) ^ 3 * w p *
      (((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 : ℝ) : ℂ)⁻¹) MeasureTheory.volume 0 pMax :=
    (((Complex.continuous_ofReal.pow 3).mul hw).mul
      (Continuous.inv₀ (by fun_prop) hden)).intervalIntegrable _ _
  let g := fun u => (spectralKernel u B : ℂ) * ((A + u : ℝ) : ℂ) * w (Real.sqrt (max 0 ((A + u) / v ^ 2)))
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_spectralKernel_fixed_broadening B hB)).mul
      (by fun_prop)).mul (hw.comp (by fun_prop))
  have _hg := hg.intervalIntegrable (μ := MeasureTheory.volume) (-A) (v ^ 2 * pMax ^ 2 - A)
  rw [← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (Real.integral_radialQuadratic_smul_comp v A pMax g hg)
  apply intervalIntegral.integral_congr
  intro p hp
  have hi : p ∈ Set.Icc (0 : ℝ) pMax := by
    simpa only [Set.uIcc_of_le hpMax] using hp
  have hs : (A + (v ^ 2 * p ^ 2 - A)) / v ^ 2 = p ^ 2 := by
    field_simp [pow_ne_zero 2 hv]
    ring
  have hd : B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2 = (A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 := by ring
  have hn : (A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB)).ne'
  dsimp [g, spectralKernel]
  rw [ite_eq_right hB]
  rw [hs, max_eq_right (sq_nonneg p), Real.sqrt_sq_eq_abs, abs_of_nonneg hi.1, hd]
  rw [Complex.ofReal_div, div_eq_mul_inv]
  generalize (((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 : ℝ) : ℂ)⁻¹ = c
  push_cast
  ring

end Lorentzian
