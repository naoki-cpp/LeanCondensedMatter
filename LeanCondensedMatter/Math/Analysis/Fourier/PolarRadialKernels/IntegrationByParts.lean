import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option linter.style.header false

/-!
# Radial Fourier integration by parts

The exact first-harmonic recurrence and derivative identities imply
`(z K₁(z))' = i z K₀(z)`. Its scaled version is the integration-by-parts
identity for weighted radial Fourier integrals (cf. NIST DLMF 10.6.6, ν = k = 1). The improper limit follows
when the upper boundary vanishes and the derivative remainder is integrable.
-/

namespace PolarRadialKernels

noncomputable section

/-- The scaled radial primitive. The Fourier scale `c` may have either
sign, and the formula remains valid for `c = 0`. -/
theorem polarFourierFirstCosineAngularKernel_radialPrimitive_hasDerivAt
    (c p : ℝ) :
    HasDerivAt (fun x : ℝ =>
      (x : ℂ) * polarFourierAngularKernel 1 (x * c))
      (Complex.I * (c : ℂ) * (p : ℂ) *
        polarFourierAngularKernel 0 (p * c)) p := by
  have harg : HasDerivAt (fun x : ℝ => x * c) c p := by
    simpa using (hasDerivAt_id p).mul_const c
  have hk' := (polarFourierFirstCosineAngularKernel_hasDerivAt
    (p * c)).scomp p harg
  have hk : HasDerivAt
      (fun x : ℝ => polarFourierAngularKernel 1 (x * c))
      ((c : ℂ) * ((Complex.I / 2) *
        (polarFourierAngularKernel 0 (p * c) +
          polarFourierAngularKernel 2 (p * c)))) p := by
    convert hk' using 1
    · rfl
  have h := ((hasDerivAt_id p).ofReal_comp).mul hk
  have hrec :=
    polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second (p * c)
  have hcoef :
      polarFourierAngularKernel 1 (p * c) +
        (p : ℂ) *
          (((Complex.I / 2) *
            (polarFourierAngularKernel 0 (p * c) +
              polarFourierAngularKernel 2 (p * c))) * (c : ℂ)) =
        Complex.I * (c : ℂ) * (p : ℂ) *
          polarFourierAngularKernel 0 (p * c) := by
    have hrec' :
        2 * polarFourierAngularKernel 1 (p * c) =
          Complex.I * ((p : ℂ) * (c : ℂ)) *
            (polarFourierAngularKernel 0 (p * c) -
              polarFourierAngularKernel 2 (p * c)) := by
      simpa only [Complex.ofReal_mul] using hrec
    calc
      _ = Complex.I * (c : ℂ) * (p : ℂ) *
            polarFourierAngularKernel 0 (p * c) +
          (1 / 2 : ℂ) *
            (2 * polarFourierAngularKernel 1 (p * c) -
              Complex.I * ((p : ℂ) * (c : ℂ)) *
                (polarFourierAngularKernel 0 (p * c) -
                  polarFourierAngularKernel 2 (p * c))) := by ring
      _ = _ := by rw [hrec']; ring
  convert h using 1
  · rfl
  · calc
      _ = polarFourierAngularKernel 1 (p * c) +
          (p : ℂ) *
            (((Complex.I / 2) *
              (polarFourierAngularKernel 0 (p * c) +
                polarFourierAngularKernel 2 (p * c))) * (c : ℂ)) :=
        hcoef.symm
      _ = _ := by
        simp only [Complex.ofReal_one, one_mul, id_eq]
        ring

private theorem intervalIntegrable_radialKernel_mul_weight
    (c a b : ℝ) (weight weight' : ℝ → ℂ)
    (hweight : ∀ p ∈ Set.uIcc a b, HasDerivWithinAt weight (weight' p) (Set.uIcc a b) p) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) * weight p)
      MeasureTheory.volume a b := by
  have hw : ContinuousOn weight (Set.uIcc a b) := fun p hp => (hweight p hp).continuousWithinAt
  exact ((Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel 0).comp
    (continuous_id.mul continuous_const))).continuousOn.mul hw).intervalIntegrable

/-- Integration by parts for a finite radial Fourier transform, with no
restriction on the (possibly zero or negative) Fourier scale `c`. The weight
needs a derivative only on the integration interval, and that derivative need only be integrable.
The first harmonic replaces the zeroth one at the cost of differentiating
the radial weight. This is the exact finite-cutoff identity used before
taking an improper radial Fourier limit. -/
theorem integral_polarFourierZerothAngularKernel_mul_weight_by_parts
    (c a b : ℝ) (weight weight' : ℝ → ℂ)
    (hweight : ∀ p ∈ Set.uIcc a b, HasDerivWithinAt weight (weight' p) (Set.uIcc a b) p)
    (hweight' : IntervalIntegrable weight' MeasureTheory.volume a b) :
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierAngularKernel 0 (p * c) * weight p) =
      ((b : ℂ) * polarFourierAngularKernel 1 (b * c) * weight b) -
      ((a : ℂ) * polarFourierAngularKernel 1 (a * c) * weight a) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) * weight' p) := by
  let u : ℝ → ℂ := fun p =>
    (p : ℂ) * polarFourierAngularKernel 1 (p * c)
  let u' : ℝ → ℂ := fun p =>
    Complex.I * (c : ℂ) * (p : ℂ) *
      polarFourierAngularKernel 0 (p * c)
  have _hi := intervalIntegrable_radialKernel_mul_weight c a b weight weight' hweight
  have hu : Continuous u := Complex.continuous_ofReal.mul
    ((continuous_polarFourierAngularKernel 1).comp (continuous_id.mul continuous_const))
  have _hi' := hweight'.continuousOn_mul hu.continuousOn
  have hu' : Continuous u' := (continuous_const.mul Complex.continuous_ofReal).mul
    ((continuous_polarFourierAngularKernel 0).comp (continuous_id.mul continuous_const))
  have hw : ContinuousOn weight (Set.uIcc a b) := fun p hp => (hweight p hp).continuousWithinAt
  have _hparts := (hw.mul hu'.continuousOn).intervalIntegrable (μ := MeasureTheory.volume)
  have _hproduct := hweight'.mul_continuousOn hu.continuousOn
  have _hscaled := _hi.const_mul (Complex.I * (c : ℂ))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := weight) (v := u) (u' := weight') (v' := u') hweight
    (fun p _ => (polarFourierFirstCosineAngularKernel_radialPrimitive_hasDerivAt c p).hasDerivWithinAt)
    hweight' (hu'.intervalIntegrable a b)
  rw [← intervalIntegral.integral_const_mul]
  rw [show (fun p : ℝ => Complex.I * (c : ℂ) *
      ((p : ℂ) * polarFourierAngularKernel 0 (p * c) * weight p)) =
      (fun p => weight p * u' p) from funext fun p => by dsimp [u']; ring, h]
  simp only [u, mul_comm (weight b), mul_comm (weight a), mul_comm (weight' _)]

end

end PolarRadialKernels

/-! ## Improper radial Fourier limit -/

namespace PolarRadialKernels

noncomputable section

open MeasureTheory
open Filter
open scoped Interval

/-- A convergence bridge for finite radial Fourier transforms. The first
angular harmonic is a primitive of the zeroth angular harmonic and the
infinite-cutoff limit is precisely the integral of the derivative term.
Regularity is required only on the upper ray. Boundary decay and integrability
of the remainder are separate assumptions, not consequences of integration by parts. -/
theorem tendsto_integral_polarFourierZerothAngularKernel_of_by_parts
    (c a : ℝ) (hc : c ≠ 0)
    (weight weight' : ℝ → ℂ)
    (hweight : ∀ p ∈ Set.Ici a, HasDerivWithinAt weight (weight' p) (Set.Ici a) p)
    (hweight' : ContinuousOn weight' (Set.Ici a))
    (hint : IntegrableOn
      (fun p : ℝ => (p : ℂ) *
        polarFourierAngularKernel 1 (p * c) * weight' p)
      (Set.Ioi a))
    (hboundary : Tendsto
      (fun b : ℝ => (b : ℂ) *
        polarFourierAngularKernel 1 (b * c) * weight b)
      atTop (nhds 0)) :
    Tendsto
      (fun b : ℝ => ∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) * weight p)
      atTop
      (nhds ((-((a : ℂ) *
          polarFourierAngularKernel 1 (a * c) * weight a) -
        ∫ p in Set.Ioi a, (p : ℂ) *
          polarFourierAngularKernel 1 (p * c) * weight' p) /
          (Complex.I * (c : ℂ)))) := by
  let boundary : ℝ → ℂ := fun t =>
    (t : ℂ) * polarFourierAngularKernel 1 (t * c) * weight t
  let remainder : ℝ → ℂ := fun t =>
    (t : ℂ) * polarFourierAngularKernel 1 (t * c) * weight' t
  have hsub (b : ℝ) (hb : a ≤ b) : Set.uIcc a b ⊆ Set.Ici a := by
    rw [Set.uIcc_of_le hb]
    exact Set.Icc_subset_Ici_self
  have _hi (b : ℝ) (hb : a ≤ b) := intervalIntegrable_radialKernel_mul_weight
    c a b weight weight' (fun p hp => (hweight p (hsub b hb hp)).mono (hsub b hb))
  have _hi' (b : ℝ) (hb : a ≤ b) : IntervalIntegrable remainder volume a b :=
    (hweight'.mono (hsub b hb)).intervalIntegrable.continuousOn_mul
      (Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel 1).comp
        (continuous_id.mul continuous_const))).continuousOn
  have hrem : Tendsto
      (fun b : ℝ => ∫ p in a..b, remainder p)
      atTop (nhds (∫ p in Set.Ioi a, remainder p)) :=
    intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have hnum : Tendsto
      (fun b : ℝ => boundary b - boundary a - ∫ p in a..b, remainder p)
      atTop
      (nhds (-(boundary a) - ∫ p in Set.Ioi a, remainder p)) := by
    simpa only [zero_sub] using
      ((hboundary.sub_const (boundary a)).sub hrem)
  have hfactor : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have hlim := hnum.div_const (Complex.I * (c : ℂ))
  have hrewrite (b : ℝ) (hb : a ≤ b) :
      (∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) * weight p) =
      (boundary b - boundary a - ∫ p in a..b, remainder p) /
        (Complex.I * (c : ℂ)) := by
    apply (eq_div_iff hfactor).2
    have hsub := hsub b hb
    have h := integral_polarFourierZerothAngularKernel_mul_weight_by_parts
      c a b weight weight' (fun p hp => (hweight p (hsub hp)).mono hsub)
      ((hweight'.mono hsub).intervalIntegrable)
    rw [mul_comm]
    exact h
  change Tendsto
    (fun b : ℝ => ∫ p in a..b,
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) * weight p)
    atTop
    (nhds ((-(boundary a) - ∫ p in Set.Ioi a, remainder p) /
      (Complex.I * (c : ℂ))))
  exact hlim.congr' ((eventually_ge_atTop a).mono fun b hb => (hrewrite b hb).symm)

end

end PolarRadialKernels
