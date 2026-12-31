import LeanCondensedMatter.Models.MassiveDirac.Propagator.Basic
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Finite radial Fourier transform of a continuous radial profile

For a Dirac resolvent, specialize the profile to the reciprocal denominator
after proving regularity. The outer momentum bound is independent of the profile.
The derivative uses the positive Fourier phase and holds also at radius zero.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport PolarRadialKernels MeasureTheory
open scoped Interval

variable (f : ℝ → ℂ) (hbar P : ℝ) (hf : Continuous f)

include hf in
private theorem radialGreen_integrable [_hbar_ne : NeZero hbar] (r : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * f p *
      polarFourierAngularKernel 0 (p * r / hbar)) volume 0 P :=
  ((Complex.continuous_ofReal.mul hf).mul
    ((continuous_polarFourierAngularKernel 0).comp
      (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop))).intervalIntegrable (μ := volume) 0 P

include hf in
theorem radialGreen_deriv_integrable [_hbar_ne : NeZero hbar] (r : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * f p *
      (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) volume 0 P :=
  ((Complex.continuous_ofReal.mul hf).mul
      ((show Continuous (fun p : ℝ => Complex.I * ((p / hbar : ℝ) : ℂ)) by fun_prop).mul
        ((continuous_polarFourierAngularKernel 1).comp
          (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop)))).intervalIntegrable (μ := volume) 0 P

/-- Scalar Fourier generator with the physical momentum measure. -/
def radialGreenGenerator (f : ℝ → ℂ) (hbar : ℝ) [NeZero hbar] (P : ℝ)
    (hf : Continuous f) (r : ℝ) : ℂ :=
  have _hi := radialGreen_integrable f hbar P hf r
  (momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
    (p : ℂ) * f p * polarFourierAngularKernel 0 (p * r / hbar)

/-- Differentiation of the zeroth angular moment gives the first angular moment. -/
theorem radialGreenGenerator_hasDerivAt [NeZero hbar] (r : ℝ) :
    have _hi := radialGreen_deriv_integrable f hbar P hf r
    HasDerivAt (radialGreenGenerator f hbar P hf)
      ((momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
        (p : ℂ) * f p *
          (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) r := by
  intro hi
  have _hi₀ := radialGreen_integrable f hbar P hf r
  exact (hasDerivAt_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) * f p)
    (Complex.continuous_ofReal.mul hf) P hbar r).const_mul (momentumMeasurePrefactor hbar : ℂ)

end

end QuantumTheory.Models.MassiveDirac
