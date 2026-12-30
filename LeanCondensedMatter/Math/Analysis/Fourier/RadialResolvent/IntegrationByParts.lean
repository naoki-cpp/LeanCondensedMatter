import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Quadratic radial resolvent Fourier integration and UV-limit bridge

Finite-interval integration by parts and a conditional improper Fourier limit for a fixed
complex quadratic spectral center.
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- The inverse of the quadratic radial denominator has an
explicit real-radial derivative whenever the denominator stays nonzero. -/
private theorem hasDerivWithinAt_inv
    (v p : ℝ) (center : ℂ) {s : Set ℝ} (hp : p ∈ s)
    (hden : ∀ q ∈ s, center - ((v ^ 2 * q ^ 2 : ℝ) : ℂ) ≠ 0) :
    HasDerivWithinAt
      (fun q : ℝ => ((center - ((v ^ 2 * q ^ 2 : ℝ) : ℂ)))⁻¹)
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2) s p := by
  apply ((hasDerivAt_denominator v p center).hasDerivWithinAt.inv (hden p hp)).congr_deriv
  rw [div_eq_mul_inv, inv_pow]
  ring

private theorem continuousOn_derivative (v : ℝ) (center : ℂ) (s : Set ℝ)
    (hden : ∀ p ∈ s, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    ContinuousOn (fun p : ℝ =>
      (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2) s := by
  have h : Continuous (fun p : ℝ => center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact fun p hp => (continuous_const.mul Complex.continuous_ofReal).continuousWithinAt.mul
    ((h.continuousWithinAt.inv₀ (hden p hp)).pow 2)

/-- Integration by parts moves the radial derivative onto the resolvent. -/
theorem integral_fourierKernel_by_parts
    (v c a b : ℝ) (center : ℂ)
    (hden : ∀ p ∈ Set.uIcc a b, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0) :
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierAngularKernel 0 (p * c) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹) =
      ((b : ℂ) * polarFourierAngularKernel 1 (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹) -
      ((a : ℂ) * polarFourierAngularKernel 1 (a * c) *
        ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) := by
  have hK (n : ℕ) : Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel n (p * c)) :=
    Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel n).comp
      (continuous_id.mul continuous_const))
  have hd : Continuous (fun p : ℝ => center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have _hi := ((hK 0).continuousOn.mul (hd.continuousOn.inv₀ hden)).intervalIntegrable (μ := volume)
  have hder := continuousOn_derivative v center _ hden
  have _hrem := ((hK 1).continuousOn.mul hder).intervalIntegrable (μ := volume)
  exact integral_polarFourierZerothAngularKernel_mul_weight_by_parts
    c a b
    (fun p : ℝ => ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
    (fun p : ℝ => (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
      ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)
    (fun p hp => hasDerivWithinAt_inv v p center hp hden)
    hder.intervalIntegrable

/-- A cutoff limit theorem for a quadratic Fourier resolvent,
assuming exactly the two ultraviolet conditions isolated by the preceding
finite-interval integration-by-parts theorem. This statement keeps the
complex spectral center fixed while its radial integration cutoff increases.
-/
theorem tendsto_fourierTail_of_integrableOn
    (v c a : ℝ) (center : ℂ) (hc : c ≠ 0)
    (hden : ∀ p ∈ Set.Ici a, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0)
    (hint : IntegrableOn (fun p : ℝ =>
      (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
        ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2))
      (Set.Ioi a))
    (hboundary : Filter.Tendsto (fun b : ℝ =>
      (b : ℂ) * polarFourierAngularKernel 1 (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun b : ℝ => ∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop
      (nhds ((-((a : ℂ) *
          polarFourierAngularKernel 1 (a * c) *
          ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
        ∫ p in Set.Ioi a, (p : ℂ) *
          polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) /
        (Complex.I * (c : ℂ)))) := by
  exact tendsto_integral_polarFourierZerothAngularKernel_of_by_parts
    c a hc
    (fun p : ℝ => ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
    (fun p : ℝ => (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
      ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)
    (fun p hp => hasDerivWithinAt_inv v p center hp hden)
    (continuousOn_derivative v center _ hden) hint hboundary

end

end RadialResolvent
