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
theorem hasDerivAt_inv
    (v p : ℝ) (center : ℂ)
    (hden : (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0) :
    HasDerivAt
      (fun q : ℝ => ((center - ((v ^ 2 * q ^ 2 : ℝ) : ℂ)))⁻¹)
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2) p := by
  have hinv := (hasDerivAt_denominator v p center).fun_inv hden
  convert hinv using 1
  · rw [div_eq_mul_inv, inv_pow]
    ring

private theorem continuous_derivative (v : ℝ) (center : ℂ)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    Continuous (fun p : ℝ =>
      (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2) := by
  have hDcont : Continuous
      (fun p : ℝ => (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
    fun_prop
  have hInvCont : Continuous
      (fun p : ℝ => ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹) :=
    hDcont.inv₀ hden
  exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul
    (hInvCont.pow 2)

/-- Integration by parts moves the radial derivative onto the resolvent. -/
theorem integral_fourierKernel_by_parts
    (v c a b : ℝ) (center : ℂ)
    (hden : ∀ p : ℝ, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0) :
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierZerothAngularKernel (p * c) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹) =
      ((b : ℂ) * polarFourierFirstCosineAngularKernel (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹) -
      ((a : ℂ) * polarFourierFirstCosineAngularKernel (a * c) *
        ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierFirstCosineAngularKernel (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) := by
  exact integral_polarFourierZerothAngularKernel_mul_weight_by_parts
    c a b
    (fun p : ℝ => ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
    (fun p : ℝ => (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
      ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)
    (fun p => hasDerivAt_inv v p center (hden p))
    (continuous_derivative v center hden)

/-- A cutoff limit theorem for a quadratic Fourier resolvent,
assuming exactly the two ultraviolet conditions isolated by the preceding
finite-interval integration-by-parts theorem. This statement keeps the
complex spectral center fixed while its radial integration cutoff increases.
-/
theorem tendsto_fourierTail_of_integrableOn
    (v c a : ℝ) (center : ℂ) (hc : c ≠ 0)
    (hden : ∀ p : ℝ, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0)
    (hint : IntegrableOn (fun p : ℝ =>
      (p : ℂ) * polarFourierFirstCosineAngularKernel (p * c) *
        ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2))
      (Set.Ioi a))
    (hboundary : Filter.Tendsto (fun b : ℝ =>
      (b : ℂ) * polarFourierFirstCosineAngularKernel (b * c) *
        ((center - ((v ^ 2 * b ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun b : ℝ => ∫ p in a..b,
        (p : ℂ) * polarFourierZerothAngularKernel (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop
      (nhds ((-((a : ℂ) *
          polarFourierFirstCosineAngularKernel (a * c) *
          ((center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ)))⁻¹) -
        ∫ p in Set.Ioi a, (p : ℂ) *
          polarFourierFirstCosineAngularKernel (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)) /
        (Complex.I * (c : ℂ)))) := by
  exact tendsto_integral_polarFourierZerothAngularKernel_of_by_parts
    c a hc
    (fun p : ℝ => ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
    (fun p : ℝ => (2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
      ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)
    (fun p => hasDerivAt_inv v p center (hden p))
    (continuous_derivative v center hden) hint hboundary

end

end RadialResolvent
