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

private theorem integrableOn_fourierBesselRemainder
    (v c a : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntegrableOn (fun p : ℝ => (p : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I * Complex.besselJ 1 ((p * c : ℝ) : ℂ)) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) * (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2))
      (Set.Ioi a) := by
  simpa only [polarFourierAngularKernel_eq_besselJ, Nat.cast_one, pow_one] using
    integrableOn_fourierRemainder_of_ne v c a center hv hden

/-- Exact change of angular basis at any split point. -/
theorem splitIntegral_eq_besselJ
    (v c a : ℝ) (center : ℂ) (hv : v ≠ 0) (hc : c ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    splitIntegral v c a center hv hc hden =
      (∫ p in (0 : ℝ)..a,
          (p : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * c : ℝ) : ℂ)) *
            (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) +
        ((-((a : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
              Complex.besselJ 1 ((a * c : ℝ) : ℂ)) *
            (center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ))⁻¹) -
          ∫ p in Set.Ioi a,
            (p : ℂ) *
              (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
                Complex.besselJ 1 ((p * c : ℝ) : ℂ)) *
              ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
                (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2)) /
          (Complex.I * (c : ℂ))) := by
  have _hi := intervalIntegrable_fourierBesselIntegrand v c a center hden
  have _ht := integrableOn_fourierBesselRemainder v c a center hv hden
  unfold splitIntegral
  simp only [polarFourierAngularKernel_eq_besselJ, Nat.cast_zero, Nat.cast_one,
    pow_zero, pow_one, mul_one]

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
