import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit

set_option linter.style.header false

/-!
# Radial resolvent in the Fourier–Bessel representation

With the full angular integral, the zeroth and first cosine harmonics are
`2π J₀` and `2π i J₁` ([DLMF 10.9.2](https://dlmf.nist.gov/10.9.E2)).
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels
open MeasureTheory
open scoped Interval

private theorem intervalIntegrable_fourierBesselIntegrand (v c b : ℝ) (center : ℂ)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * c : ℝ) : ℂ)) *
      (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) volume 0 b := by
  simpa only [polarFourierAngularKernel_eq_besselJ, Nat.cast_zero, pow_zero, mul_one] using
    (continuous_fourierIntegrand v c center hden).intervalIntegrable (μ := volume) 0 b

/-- Exact order-zero Bessel-J resolvent UV limit, with an explicitly
identified split integral and a standard complex spectral branch condition.
In particular, the coefficient of J₀ is `2π`, not unity. -/
theorem tendsto_fourierBesselIntegral
    (v c : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0) (hcenter : center.im ≠ 0) :
    Filter.Tendsto
      (fun b : ℝ => ∫ p in (0 : ℝ)..b,
        (p : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((p * c : ℝ) : ℂ)) *
          (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
      Filter.atTop
      (nhds (fourierTransform v c center hv hc (radialDenominator_ne v hcenter))) := by
  have _hi (b : ℝ) := intervalIntegrable_fourierBesselIntegrand v c b center (radialDenominator_ne v hcenter)
  simpa only [polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero] using
    tendsto_fourierIntegral v c center hv hc hcenter

end

end RadialResolvent
