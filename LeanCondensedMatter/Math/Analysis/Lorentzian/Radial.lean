import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel

set_option linter.style.header false

/-!
# Cubic radial moments of the Lorentzian spectral kernel

Changing variables to `u = v²p² − A` gives `2v⁴p³ dp = (A + u) du`.
The cutoff is nonnegative so the inverse radial coordinate uses the positive square root.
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
        (spectralKernel u B : ℂ) * ((A + u : ℝ) : ℂ) * w (Real.sqrt ((A + u) / v ^ 2)) := by
  let g := fun u => (spectralKernel u B : ℂ) * ((A + u : ℝ) : ℂ) * w (Real.sqrt ((A + u) / v ^ 2))
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_spectralKernel_fixed_broadening B hB)).mul
      (by fun_prop)).mul (hw.comp (by fun_prop))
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
  have _hc : ((A : ℂ) - (v : ℂ) ^ 2 * (p : ℂ) ^ 2) ^ 2 + (B : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hn
  dsimp [g, spectralKernel]
  rw [ite_eq_right hB]
  rw [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg hi.1, hd]
  push_cast
  ring

end Lorentzian
