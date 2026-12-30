import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.HankelReduction
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.RCLike.Sqrt

set_option linter.style.header false

/-!
# Velocity scaling of the fixed-center UV Fourier resolvent

The radial Fourier resolvent at general nonzero velocity reduces to
the corresponding integral at unit velocity and spectral center
`center / v²`. The scaling holds for the regulated Fourier integral
at finite cutoff and for its ultraviolet limit.
The upper-half-plane transform reduces to a unit-velocity resolvent
problem, without requiring a contour integral or special-function identity.
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- On any finite interval the quadratic resolvent rescales for every interval-integrable weight. -/
theorem integral_weighted_resolvent_rescale
    (weight : ℝ → ℂ) (a b v : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hi : IntervalIntegrable weight volume a b)
    (hne : ∀ p ∈ Set.uIcc a b, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    (∫ p in a..b, weight p * (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      ((v : ℂ) ^ 2)⁻¹ *
        ∫ p in a..b, weight p * (center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ))⁻¹ := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hden (p : ℝ) :
      center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) =
        (v : ℂ) ^ 2 * (center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp [hvC]
  have hscaled (p : ℝ) (hp : p ∈ Set.uIcc a b) :
      center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro he
    exact hne p hp (by rw [hden, he, mul_zero])
  have _hi := hi.mul_continuousOn (ContinuousOn.inv₀ (by fun_prop) hne)
  have _hs := hi.mul_continuousOn (ContinuousOn.inv₀ (by fun_prop) hscaled)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [hden, mul_inv_rev]
  ac_rfl

/-- Nonreal spectral centers stay nonreal when divided by a
nonzero real squared velocity; the sign of their imaginary part is
also preserved. -/
theorem im_div_ofReal_sq
    (v : ℝ) (center : ℂ) (_hv : v ≠ 0) :
    (center / (v : ℂ) ^ 2).im = center.im / v ^ 2 := by
  rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by norm_cast]
  exact Complex.div_ofReal_im center (v ^ 2)

/-- The UV Fourier value at arbitrary nonzero real velocity is
the unit-velocity UV value at rescaled quadratic spectral center.
Both UV values are defined as limits of the same cutoff integral,
so no interchange of limits or arbitrary power-series evaluation
is required. -/
theorem fourierTransform_rescale
    (v c : ℝ) (center : ℂ) (hv : v ≠ 0) (hc : c ≠ 0)
    (hcenter : center.im ≠ 0) :
    fourierTransform v c center hv hc (radialDenominator_ne v hcenter) =
      ((v : ℂ) ^ 2)⁻¹ *
        fourierTransform 1 c (center / (v : ℂ) ^ 2) one_ne_zero hc
          (radialDenominator_ne 1 (by rw [im_div_ofReal_sq _ _ hv]; exact div_ne_zero hcenter (pow_ne_zero 2 hv))) := by
  have hcenter' :
      (center / (v : ℂ) ^ 2).im ≠ 0 := by
    rw [im_div_ofReal_sq _ _ hv]
    exact div_ne_zero hcenter (pow_ne_zero 2 hv)
  have hvel := tendsto_fourierIntegral
    v c center hv hc hcenter
  have hunit := tendsto_fourierIntegral
    1 c (center / (v : ℂ) ^ 2) one_ne_zero hc hcenter'
  apply tendsto_nhds_unique hvel
  refine (hunit.const_mul (((v : ℂ) ^ 2)⁻¹)).congr' (Filter.Eventually.of_forall ?_)
  intro b
  have _hi : IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      (center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ))⁻¹) volume 0 b := by
    simpa only [one_pow, one_mul] using
      (continuous_fourierIntegrand 1 c _ (radialDenominator_ne 1 hcenter')).intervalIntegrable
        (μ := volume) 0 b
  simpa only [one_pow, one_mul] using
    (integral_weighted_resolvent_rescale
      (fun p => (p : ℂ) * polarFourierAngularKernel 0 (p * c)) 0 b v center hv
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun p _ => radialDenominator_ne v hcenter p)).symm

open scoped ComplexOrder

/-- Principal square root under rescaling by a real square. -/
private theorem sqrt_div_ofReal_sq (v : ℝ) (center : ℂ) (_hv : v ≠ 0) :
    Complex.sqrt (center / (v : ℂ) ^ 2) = Complex.sqrt center / (|v| : ℝ) := by
  have hn : 0 ≤ (v ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have harg : center.arg + (((v ^ 2)⁻¹ : ℝ) : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hn, add_zero]
    exact ⟨Complex.neg_pi_lt_arg center, Complex.arg_le_pi center⟩
  rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.sqrt,
    Complex.mul_cpow harg]
  change Complex.sqrt center * Complex.sqrt (((v ^ 2)⁻¹ : ℝ) : ℂ) = _
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hn), Complex.ofReal_re,
    Real.sqrt_inv, Real.sqrt_sq_eq_abs, Complex.ofReal_inv, div_eq_mul_inv]

open scoped ComplexConjugate

/-- The unit-velocity outgoing identity at positive radii implies the full
two-dimensional resolvent formula. The hypothesis remains unproved.
With full angular measure and the denominator s − v²p² the coefficient
is −iπ²/v², see [Alexander, Cor. 2.2.13](https://angusalexander.me/pdf/thesis.pdf#page=29). -/
theorem fourierTransform_eq_hankel_of_one
    (hunit : ∀ (r : ℝ) (z : ℂ), ∀ (hr : 0 < r) (hz : 0 < z.im),
      fourierTransform 1 r z one_ne_zero hr.ne' (radialDenominator_ne 1 hz.ne') =
        -(Complex.I * (Real.pi : ℂ) ^ 2) * Complex.hankelH1Zero (Complex.sqrt z * r))
    (v : ℝ) (hv : v ≠ 0) :
    ∀ (c : ℝ) (s : ℂ), ∀ (hc : c ≠ 0) (hs : s.im ≠ 0),
      fourierTransform v c s hv hc (radialDenominator_ne v hs) =
        if 0 < s.im then
          -(Complex.I * ((Real.pi : ℂ) ^ 2 / (v : ℂ) ^ 2)) *
            Complex.hankelH1Zero (Complex.sqrt s * ((|c| / |v| : ℝ) : ℂ))
        else conj (-(Complex.I * ((Real.pi : ℂ) ^ 2 / (v : ℂ) ^ 2)) *
          Complex.hankelH1Zero (Complex.sqrt (conj s) * ((|c| / |v| : ℝ) : ℂ))) := by
  refine (fourierTransform_eq_iff_upper v hv (fun r z =>
    -(Complex.I * ((Real.pi : ℂ) ^ 2 / (v : ℂ) ^ 2)) *
      Complex.hankelH1Zero (Complex.sqrt z * ((r / |v| : ℝ) : ℂ)))).mpr ?_
  intro r s hr hs
  have him : 0 < (s / (v : ℂ) ^ 2).im := by
    rw [im_div_ofReal_sq _ _ hv]
    exact div_pos hs (sq_pos_of_ne_zero hv)
  rw [fourierTransform_rescale v r s hv hr.ne' hs.ne', hunit r _ hr him,
    sqrt_div_ofReal_sq _ _ hv, Complex.ofReal_div,
    show Complex.sqrt s / (|v| : ℝ) * (r : ℂ) =
      Complex.sqrt s * ((r : ℂ) / (|v| : ℝ)) by ring]
  ring

end

end RadialResolvent
