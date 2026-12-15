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
open scoped Interval ComplexConjugate

/-- Split integral in the Bessel basis, including the endpoint term. -/
def besselJSplitIntegral
    (v c a : ℝ) (center : ℂ) : ℂ :=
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
      (Complex.I * (c : ℂ)))

/-- Exact change of angular basis at any split point. -/
theorem splitIntegral_eq_besselJ
    (v c a : ℝ) (center : ℂ) :
    splitIntegral v c a center =
      besselJSplitIntegral v c a center := by
  unfold splitIntegral
    besselJSplitIntegral
  simp_rw [polarFourierZerothAngularKernel_eq_besselJ,
    polarFourierFirstCosineAngularKernel_eq_besselJ]

/-- Fourier–Bessel transform evaluated at the canonical split point. -/
def fourierBesselTransform
    (v c : ℝ) (center : ℂ) : ℂ :=
  besselJSplitIntegral
    v c (max (1 : ℝ) (2 * ‖center‖ / v ^ 2)) center

/-- The Fourier UV split integral equals the Bessel-J spectral-center value. -/
theorem fourierTransform_eq_besselJ
    (v c : ℝ) (center : ℂ) :
    fourierTransform v c center =
      fourierBesselTransform v c center := by
  unfold fourierTransform fourierBesselTransform
  exact splitIntegral_eq_besselJ
    v c (max (1 : ℝ) (2 * ‖center‖ / v ^ 2)) center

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
      (nhds (fourierBesselTransform v c center)) := by
  have hlimit := tendsto_fourierIntegral
    v c center hv hc hcenter
  rw [fourierTransform_eq_besselJ] at hlimit
  simpa only [polarFourierZerothAngularKernel_eq_besselJ] using hlimit

/-- Schwarz reflection of the Bessel-J UV value under conjugation of its
quadratic spectral center, away from the real axis. -/
theorem fourierBesselTransform_conj
    (v c : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0)
    (hcenter : center.im ≠ 0) :
    conj (fourierBesselTransform v c center) =
      fourierBesselTransform v c (conj center) := by
  calc
    conj (fourierBesselTransform v c center) =
        conj (fourierTransform v c center) := by
      rw [fourierTransform_eq_besselJ]
    _ = fourierTransform v c (conj center) :=
      fourierTransform_conj v c center hv hc hcenter
    _ = fourierBesselTransform v c (conj center) :=
      fourierTransform_eq_besselJ v c (conj center)

end

end RadialResolvent
