import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Quadratic radial resolvent

The spectral parameter is fixed, independent of the radial variable. The principal-log
primitive is valid off the real axis, with no normalization of the angular measure.
-/

namespace RadialResolvent

noncomputable section

open MeasureTheory
open scoped Interval

/-- A nonreal spectral parameter cannot meet a real pole. -/
theorem sub_ofReal_ne_zero (s : ℂ) (hs : s.im ≠ 0) (x : ℝ) : s - x ≠ 0 := by
  intro h
  exact hs (by rw [sub_eq_zero.mp h, Complex.ofReal_im])

/-- Derivative of the quadratic denominator on a real radial line. -/
theorem hasDerivAt_denominator (v p : ℝ) (s : ℂ) :
    HasDerivAt (fun q : ℝ => s - ((v ^ 2 * q ^ 2 : ℝ) : ℂ))
      (-2 * (v : ℂ) ^ 2 * (p : ℂ)) p := by
  have hcomplex :
      HasDerivAt (fun z : ℂ => s - (v : ℂ) ^ 2 * z ^ 2)
        (-2 * (v : ℂ) ^ 2 * (p : ℂ)) (p : ℂ) := by
    convert (hasDerivAt_const (p : ℂ) s).sub
        (((hasDerivAt_id (p : ℂ)).pow 2).const_mul ((v : ℂ) ^ 2)) using 1 <;>
      first | rfl | (simp only [id]; ring)
  convert hcomplex.comp_ofReal using 1
  funext q
  push_cast
  ring

/-- The path stays off the principal logarithm's cut when the spectral parameter is nonreal. -/
theorem integral_eq_log
    (v pMax : ℝ) (s : ℂ)
    (hvelocity : v ≠ 0) (hcenter : s.im ≠ 0) :
    (∫ p in (0 : ℝ)..pMax,
      (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        (Complex.log (s - ((v ^ 2 * pMax ^ 2 : ℝ) : ℂ)) -
          Complex.log (s - ((v ^ 2 * 0 ^ 2 : ℝ) : ℂ))) := by
  have hdenNe (p : ℝ) := sub_ofReal_ne_zero s hcenter (v ^ 2 * p ^ 2)
  have hdenCont :
      Continuous (fun p : ℝ => (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
    fun_prop
  have hkernelCont :
      Continuous (fun p : ℝ => ((p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)) := by
    exact (Complex.continuous_ofReal.comp continuous_id).mul
      (hdenCont.inv₀ hdenNe)
  have hlogDeriv (p : ℝ) :
      HasDerivAt
        (fun q : ℝ => Complex.log (s - ((v ^ 2 * q ^ 2 : ℝ) : ℂ)))
        ((-2 : ℂ) * (v : ℂ) ^ 2 *
          ((p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)) p := by
    have hslit :
        (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hcenter
    have hlog := (hasDerivAt_denominator v p s).clog_real hslit
    convert hlog using 1
    rw [div_eq_mul_inv]
    ring
  have hint : IntervalIntegrable
      (fun p : ℝ =>
        ((-2 : ℂ) * (v : ℂ) ^ 2) *
          ((p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹))
      volume 0 pMax :=
    (hkernelCont.const_mul ((-2 : ℂ) * (v : ℂ) ^ 2)).intervalIntegrable 0 pMax
  have hmain :
      ((-2 : ℂ) * (v : ℂ) ^ 2) *
          (∫ p in (0 : ℝ)..pMax,
            (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
        Complex.log (s - ((v ^ 2 * pMax ^ 2 : ℝ) : ℂ)) -
          Complex.log (s - ((v ^ 2 * 0 ^ 2 : ℝ) : ℂ)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun p _ => hlogDeriv p) hint
    rw [← hftc]
    rw [intervalIntegral.integral_const_mul]
  have hv : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvelocity
  have hcoeff : ((-2 : ℂ) * (v : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)
  apply mul_left_cancel₀ hcoeff
  rw [hmain]
  field_simp

/-- A pole-free quadratic radial denominator with positive real spectral
parameter has nonzero imaginary part. This uses only the radial pole
parameter. -/
theorem im_ne_zero_of_re_pos
    (v : ℝ) (center : ℂ) (hvelocity : v ≠ 0)
    (hcenterRe : 0 < center.re)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    center.im ≠ 0 := by
  intro him
  let p : ℝ := Real.sqrt center.re / v
  have hp : v ^ 2 * p ^ 2 = center.re := by
    dsimp [p]
    rw [div_pow, Real.sq_sqrt (le_of_lt hcenterRe)]
    field_simp
  have hzero : center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) = 0 := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
      linarith
    · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im]
        using him
  exact hden p hzero

end

end RadialResolvent
