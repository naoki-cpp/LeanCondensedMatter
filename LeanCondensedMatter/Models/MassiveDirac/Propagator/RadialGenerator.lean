import LeanCondensedMatter.Models.MassiveDirac.Propagator.Basic
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Finite radial Fourier transform at fixed complex spectral parameters

The outer momentum bound is independent of the choice of energy and mass.
The derivative uses the positive Fourier phase and holds also at radius zero.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport PolarRadialKernels MeasureTheory
open scoped Interval

variable (v : ℝ) (z M : ℂ) (hbar : ℝ) (P : ℝ)
    (hD : ∀ p : ℝ, massiveDiracDenominator v p 0 z M ≠ 0)

include hD in
private theorem continuous_radialWeight :
    Continuous (fun p : ℝ => (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹) := by
  have hc : Continuous (fun p : ℝ => massiveDiracDenominator v p 0 z M) := by
    unfold massiveDiracDenominator
    fun_prop
  exact Complex.continuous_ofReal.mul (hc.inv₀ hD)

include hD in
private theorem radialGreen_integrable [_hbar_ne : NeZero hbar] (r : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹ *
      polarFourierAngularKernel 0 (p * r / hbar)) volume 0 P :=
  ((continuous_radialWeight v z M hD).mul
    ((continuous_polarFourierAngularKernel 0).comp
      (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop))).intervalIntegrable (μ := volume) 0 P

include hD in
theorem radialGreen_deriv_integrable [_hbar_ne : NeZero hbar] (r : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹ *
      (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) volume 0 P :=
  ((continuous_radialWeight v z M hD).mul
      ((show Continuous (fun p : ℝ => Complex.I * ((p / hbar : ℝ) : ℂ)) by fun_prop).mul
        ((continuous_polarFourierAngularKernel 1).comp
          (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop)))).intervalIntegrable (μ := volume) 0 P

/-- Scalar Fourier generator with the physical momentum measure. -/
def radialGreenGenerator (v : ℝ) (z M : ℂ) (hbar : ℝ) [NeZero hbar] (P : ℝ)
    (hD : ∀ p : ℝ, massiveDiracDenominator v p 0 z M ≠ 0) (r : ℝ) : ℂ :=
  have _hi := radialGreen_integrable v z M hbar P hD r
  (momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
    (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹ * polarFourierAngularKernel 0 (p * r / hbar)

/-- Differentiation of the zeroth angular moment gives the first angular moment. -/
theorem radialGreenGenerator_hasDerivAt [NeZero hbar] (r : ℝ) :
    have _hi := radialGreen_deriv_integrable v z M hbar P hD r
    HasDerivAt (radialGreenGenerator v z M hbar P hD)
      ((momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
        (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹ *
          (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) r := by
  intro hi
  have _hi₀ := radialGreen_integrable v z M hbar P hD r
  exact (hasDerivAt_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) * (massiveDiracDenominator v p 0 z M)⁻¹)
    (continuous_radialWeight v z M hD) P hbar r).const_mul (momentumMeasurePrefactor hbar : ℂ)

end

end QuantumTheory.Models.MassiveDirac
