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

open MeasureTheory Filter
open scoped Interval

/-- A nonreal spectral parameter cannot meet a real pole. -/
theorem sub_ofReal_ne_zero (s : ℂ) (hs : s.im ≠ 0) (x : ℝ) : s - x ≠ 0 := by
  intro h
  exact hs (by rw [sub_eq_zero.mp h, Complex.ofReal_im])

/-- The scalar first resolvent identity, without dividing by the separation of the centers.
Compare [Teschl, §2.4, Eq. (2.81)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=87):
the denominator here is `s - x` rather than `x - s`, hence the reversed center difference. -/
theorem center_sub_mul_inv_mul (s t x : ℂ) (hs : s - x ≠ 0) (ht : t - x ≠ 0) :
    (t - s) * ((s - x)⁻¹ * (t - x)⁻¹) = (s - x)⁻¹ - (t - x)⁻¹ := by
  simpa only [sub_sub_sub_cancel_right, div_eq_mul_inv, mul_inv] using (inv_sub_inv hs ht).symm

/-- The first resolvent identity with an interval-integrable weight. Both kernels
are continuous on the integration interval, even when the two centers coincide. -/
theorem center_sub_mul_integral_inv_mul (s t : ℂ) (a b : ℝ) (d f : ℝ → ℂ)
    (hd : ContinuousOn d [[a, b]]) (hf : IntervalIntegrable f volume a b)
    (hs : ∀ p, s - d p ≠ 0) (ht : ∀ p, t - d p ≠ 0) :
    (t - s) * (∫ p in a..b, f p * ((s - d p)⁻¹ * (t - d p)⁻¹)) =
      ∫ p in a..b, f p * ((s - d p)⁻¹ - (t - d p)⁻¹) := by
  have hc (u : ℂ) (hu : ∀ p, u - d p ≠ 0) :
      ContinuousOn (fun p => (u - d p)⁻¹) [[a, b]] :=
    (continuousOn_const.sub hd).inv₀ (fun p _ => hu p)
  have hprod := hf.mul_continuousOn ((hc s hs).mul (hc t ht))
  have _hscaled := hprod.const_mul (t - s)
  have _hdiff := hf.mul_continuousOn ((hc s hs).sub (hc t ht))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  change (t - s) * (f p * ((s - d p)⁻¹ * (t - d p)⁻¹)) = _
  rw [mul_left_comm, center_sub_mul_inv_mul s t (d p) (hs p) (ht p)]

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

private theorem continuous_radialResolvent (v : ℝ) (s : ℂ) (hs : s.im ≠ 0) :
    Continuous (fun p : ℝ => (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) := by
  have hd : Continuous (fun p : ℝ => s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact Complex.continuous_ofReal.mul (hd.inv₀ fun p => sub_ofReal_ne_zero s hs _)

/-- The path stays off the principal logarithm's cut when the spectral parameter is nonreal. -/
theorem integral_eq_log
    (v pMax : ℝ) (s : ℂ)
    (hvelocity : v ≠ 0) (hcenter : s.im ≠ 0) :
    (∫ p in (0 : ℝ)..pMax,
      (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        (Complex.log (s - ((v ^ 2 * pMax ^ 2 : ℝ) : ℂ)) -
          Complex.log (s - ((v ^ 2 * 0 ^ 2 : ℝ) : ℂ))) := by
  have hkernelCont := continuous_radialResolvent v s hcenter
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
    simp only [div_eq_mul_inv, mul_assoc]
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

/-- The real part of the two-dimensional radial integral diverges logarithmically
at any fixed nonreal spectral parameter. No angular or measure factor is included. -/
theorem tendsto_integral_re_atBot (v : ℝ) (s : ℂ) (hv : v ≠ 0) (hs : s.im ≠ 0) :
    Tendsto (fun R : ℝ =>
      (∫ p in (0 : ℝ)..R, (p : ℂ) * (s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹).re)
      atTop atBot := by
  have _hk := continuous_radialResolvent v s hs
  have _hns : 0 < ‖s‖ := norm_pos_iff.mpr fun h => hs (by simp [h])
  have _hnd (p : ℝ) : 0 < ‖s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ofReal_ne_zero s hs _)
  have hsq : Tendsto (fun p : ℝ => v ^ 2 * p ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop (sq_pos_of_ne_zero hv)
  have hnorm : Tendsto (fun p : ℝ => ‖s - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun p => ?_) (tendsto_atTop_add_const_right atTop (-s.re) hsq)
    rw [norm_sub_rev]
    have h := Complex.re_le_norm (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - s)
    rw [Complex.sub_re, Complex.ofReal_re] at h
    simpa only [sub_eq_add_neg] using h
  have hlog := tendsto_atTop_add_const_right atTop (-Real.log ‖s‖)
    (Real.tendsto_log_atTop.comp hnorm)
  have hcoeff : -(((2 : ℝ) * v ^ 2)⁻¹) < 0 :=
    neg_lt_zero.mpr (inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_ne_zero hv)))
  refine ((tendsto_const_mul_atBot_of_neg hcoeff).2 hlog).congr' (Eventually.of_forall ?_)
  intro R
  dsimp only [Function.comp_apply]
  rw [integral_eq_log v R s hv hs,
    show -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) = ((-(((2 : ℝ) * v ^ 2)⁻¹) : ℝ) : ℂ)
      from by push_cast; rfl, Complex.re_ofReal_mul, Complex.sub_re, Complex.log_re, Complex.log_re]
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Complex.ofReal_zero, sub_zero,
    sub_eq_add_neg (Real.log _) (Real.log _)]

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
