import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option linter.style.header false

/-!
# Radial Fourier integration by parts

The exact first-harmonic recurrence and derivative identities imply
`(z K₁(z))' = i z K₀(z)`. Its scaled version is the integration-by-parts
identity for weighted radial Fourier integrals. The improper limit follows
when the upper boundary vanishes and the derivative remainder is integrable.
-/

namespace PolarRadialKernels

noncomputable section

/-- The scaled radial primitive. The Fourier scale `c` may have either
sign, and the formula remains valid for `c = 0`. -/
theorem polarFourierFirstCosineAngularKernel_radialPrimitive_hasDerivAt
    (c p : ℝ) :
    HasDerivAt (fun x : ℝ =>
      (x : ℂ) * polarFourierFirstCosineAngularKernel (x * c))
      (Complex.I * (c : ℂ) * (p : ℂ) *
        polarFourierZerothAngularKernel (p * c)) p := by
  have harg : HasDerivAt (fun x : ℝ => x * c) c p := by
    simpa using (hasDerivAt_id p).mul_const c
  have hk' := (polarFourierFirstCosineAngularKernel_hasDerivAt
    (p * c)).scomp p harg
  have hk : HasDerivAt
      (fun x : ℝ => polarFourierFirstCosineAngularKernel (x * c))
      ((c : ℂ) * ((Complex.I / 2) *
        (polarFourierZerothAngularKernel (p * c) +
          polarFourierSecondCosineAngularKernel (p * c)))) p := by
    convert hk' using 1
    · rfl
  have h := ((hasDerivAt_id p).ofReal_comp).mul hk
  have hrec :=
    polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second (p * c)
  have hcoef :
      polarFourierFirstCosineAngularKernel (p * c) +
        (p : ℂ) *
          (((Complex.I / 2) *
            (polarFourierZerothAngularKernel (p * c) +
              polarFourierSecondCosineAngularKernel (p * c))) * (c : ℂ)) =
        Complex.I * (c : ℂ) * (p : ℂ) *
          polarFourierZerothAngularKernel (p * c) := by
    have hrec' :
        2 * polarFourierFirstCosineAngularKernel (p * c) =
          Complex.I * ((p : ℂ) * (c : ℂ)) *
            (polarFourierZerothAngularKernel (p * c) -
              polarFourierSecondCosineAngularKernel (p * c)) := by
      simpa only [Complex.ofReal_mul] using hrec
    calc
      _ = Complex.I * (c : ℂ) * (p : ℂ) *
            polarFourierZerothAngularKernel (p * c) +
          (1 / 2 : ℂ) *
            (2 * polarFourierFirstCosineAngularKernel (p * c) -
              Complex.I * ((p : ℂ) * (c : ℂ)) *
                (polarFourierZerothAngularKernel (p * c) -
                  polarFourierSecondCosineAngularKernel (p * c))) := by ring
      _ = _ := by rw [hrec']; ring
  convert h using 1
  · rfl
  · calc
      _ = polarFourierFirstCosineAngularKernel (p * c) +
          (p : ℂ) *
            (((Complex.I / 2) *
              (polarFourierZerothAngularKernel (p * c) +
                polarFourierSecondCosineAngularKernel (p * c))) * (c : ℂ)) :=
        hcoef.symm
      _ = _ := by
        simp only [Complex.ofReal_one, one_mul, id_eq]
        ring

/-- Integration by parts for a finite radial Fourier transform, with no
restriction on the (possibly zero or negative) Fourier scale `c`.
The first harmonic replaces the zeroth one at the cost of differentiating
the radial weight. This is the exact finite-cutoff identity used before
taking an improper radial Fourier limit. -/
theorem integral_polarFourierZerothAngularKernel_mul_weight_by_parts
    (c a b : ℝ) (weight weight' : ℝ → ℂ)
    (hweight : ∀ p : ℝ, HasDerivAt weight (weight' p) p)
    (hweight' : Continuous weight') :
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierZerothAngularKernel (p * c) * weight p) =
      ((b : ℂ) * polarFourierFirstCosineAngularKernel (b * c) * weight b) -
      ((a : ℂ) * polarFourierFirstCosineAngularKernel (a * c) * weight a) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierFirstCosineAngularKernel (p * c) * weight' p) := by
  let u : ℝ → ℂ := fun p =>
    (p : ℂ) * polarFourierFirstCosineAngularKernel (p * c)
  let u' : ℝ → ℂ := fun p =>
    Complex.I * (c : ℂ) * (p : ℂ) *
      polarFourierZerothAngularKernel (p * c)
  have hc0 : Continuous (fun p : ℝ => polarFourierZerothAngularKernel (p * c)) :=
    continuous_polarFourierZerothAngularKernel.comp
      (continuous_id.mul continuous_const)
  have hc1 : Continuous (fun p : ℝ => polarFourierFirstCosineAngularKernel (p * c)) :=
    continuous_polarFourierFirstCosineAngularKernel.comp
      (continuous_id.mul continuous_const)
  have hcu : Continuous u :=
    (Complex.continuous_ofReal.comp continuous_id).mul hc1
  have hcu' : Continuous u' :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_id)).mul hc0
  have hcw : Continuous weight :=
    continuous_iff_continuousAt.mpr fun p => (hweight p).continuousAt
  have hfirst : IntervalIntegrable
      (fun p : ℝ => u' p * weight p) MeasureTheory.volume a b :=
    (hcu'.mul hcw).intervalIntegrable a b
  have hsecond : IntervalIntegrable
      (fun p : ℝ => u p * weight' p) MeasureTheory.volume a b :=
    (hcu.mul hweight').intervalIntegrable a b
  have hmain := intervalIntegral.integral_deriv_mul_eq_sub
    (a := a) (b := b) (u := u) (v := weight)
    (u' := u') (v' := weight')
    (fun p _ => polarFourierFirstCosineAngularKernel_radialPrimitive_hasDerivAt c p)
    (fun p _ => hweight p)
    (hcu'.intervalIntegrable a b) (hweight'.intervalIntegrable a b)
  have hsum :
      (∫ p in a..b, u' p * weight p) +
        (∫ p in a..b, u p * weight' p) =
          u b * weight b - u a * weight a := by
    rw [← intervalIntegral.integral_add hfirst hsecond]
    exact hmain
  calc
    _ = ∫ p in a..b, u' p * weight p := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro p _
      dsimp [u']
      ring
    _ = (u b * weight b - u a * weight a) -
          (∫ p in a..b, u p * weight' p) :=
      eq_sub_iff_add_eq.mpr hsum
    _ = _ := rfl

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
The hypotheses concern only the upper boundary and its integrability;
they are not silently discharged by the finite-cutoff part-integration law. -/
theorem tendsto_integral_polarFourierZerothAngularKernel_of_by_parts
    (c a : ℝ) (hc : c ≠ 0)
    (weight weight' : ℝ → ℂ)
    (hweight : ∀ p : ℝ, HasDerivAt weight (weight' p) p)
    (hweight' : Continuous weight')
    (hint : IntegrableOn
      (fun p : ℝ => (p : ℂ) *
        polarFourierFirstCosineAngularKernel (p * c) * weight' p)
      (Set.Ioi a))
    (hboundary : Tendsto
      (fun b : ℝ => (b : ℂ) *
        polarFourierFirstCosineAngularKernel (b * c) * weight b)
      atTop (nhds 0)) :
    Tendsto
      (fun b : ℝ => ∫ p in a..b,
        (p : ℂ) * polarFourierZerothAngularKernel (p * c) * weight p)
      atTop
      (nhds ((-((a : ℂ) *
          polarFourierFirstCosineAngularKernel (a * c) * weight a) -
        ∫ p in Set.Ioi a, (p : ℂ) *
          polarFourierFirstCosineAngularKernel (p * c) * weight' p) /
          (Complex.I * (c : ℂ)))) := by
  let boundary : ℝ → ℂ := fun t =>
    (t : ℂ) * polarFourierFirstCosineAngularKernel (t * c) * weight t
  let remainder : ℝ → ℂ := fun t =>
    (t : ℂ) * polarFourierFirstCosineAngularKernel (t * c) * weight' t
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
  have hrewrite (b : ℝ) :
      (∫ p in a..b,
        (p : ℂ) * polarFourierZerothAngularKernel (p * c) * weight p) =
      (boundary b - boundary a - ∫ p in a..b, remainder p) /
        (Complex.I * (c : ℂ)) := by
    apply (eq_div_iff hfactor).2
    have h := integral_polarFourierZerothAngularKernel_mul_weight_by_parts
      c a b weight weight' hweight hweight'
    simpa only [boundary, remainder, mul_comm] using h
  change Tendsto
    (fun b : ℝ => ∫ p in a..b,
      (p : ℂ) * polarFourierZerothAngularKernel (p * c) * weight p)
    atTop
    (nhds ((-(boundary a) - ∫ p in Set.Ioi a, remainder p) /
      (Complex.I * (c : ℂ))))
  exact hlim.congr' (Filter.Eventually.of_forall (fun b => (hrewrite b).symm))

end

end PolarRadialKernels
