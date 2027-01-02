import LeanCondensedMatter.Models.MassiveDirac.Propagator.Basic
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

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

/-- Second radial derivative, including the zeroth and second angular harmonics. -/
theorem radialGreenGenerator_hasDerivAt_deriv [NeZero hbar] (radius : ℝ) :
    have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel n).comp (by fun_prop)
    have hq : Continuous (fun p : ℝ => ((p / hbar : ℝ) : ℂ)) := by fun_prop
    have _hi := (((Complex.continuous_ofReal.mul hf).mul (continuous_const.mul hq :
      Continuous (fun p => Complex.I * ((p / hbar : ℝ) : ℂ)))).mul
      (hq.mul (((hk 0).add (hk 2)).const_mul (Complex.I / 2)))).intervalIntegrable
      (μ := volume) 0 P
    HasDerivAt (deriv (radialGreenGenerator f hbar P hf))
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..P,
          ((p : ℂ) *
            f p *
            (Complex.I * ((p / hbar : ℝ) : ℂ))) *
            (((p / hbar : ℝ) : ℂ) *
              ((Complex.I / 2) *
                (polarFourierAngularKernel 0 (p * radius / hbar) +
                  polarFourierAngularKernel 2 (p * radius / hbar)))))
      radius := by
  intro hk hq hi
  have _hi₀ (r : ℝ) := radialGreen_integrable f hbar P hf r
  exact hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) * f p) (Complex.continuous_ofReal.mul hf)
    (momentumMeasurePrefactor hbar : ℂ) P hbar radius

/-- The signed-radius form of the traceless Hessian needs no division by radius. -/
theorem radialGreenGenerator_tracelessHessian [NeZero hbar] (radius : ℝ) :
    have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 2 (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel 2).comp (by fun_prop)
    have _hi := (((Complex.continuous_ofReal.pow 3).mul hk).mul hf).intervalIntegrable
      (μ := volume) 0 P
    have _hd₁ := (radialGreenGenerator_hasDerivAt f hbar P hf radius).differentiableAt
    have _hd := (radialGreenGenerator_hasDerivAt_deriv f hbar P hf radius).differentiableAt
    (hbar : ℂ) ^ 2 *
      ((radius : ℂ) * deriv (deriv (radialGreenGenerator f hbar P hf)) radius -
        deriv (radialGreenGenerator f hbar P hf) radius) =
      -(radius : ℂ) * (momentumMeasurePrefactor hbar : ℂ) *
        ∫ p in (0 : ℝ)..P, (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar) * f p := by
  intro hk hi hd₁ hd
  have _hfirst := ((hasDerivAt_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hf) P hbar radius).const_mul
      (momentumMeasurePrefactor hbar : ℂ)).differentiableAt
  have _hsecond := (hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hf) (momentumMeasurePrefactor hbar : ℂ)
      P hbar radius).differentiableAt
  have _hi₀ (r : ℝ) := radialGreen_integrable f hbar P hf r
  have _hi₂ := (((Complex.continuous_ofReal.pow 2).mul hk).mul
    (Complex.continuous_ofReal.mul hf)).intervalIntegrable (μ := volume) 0 P
  have h := prefactor_integral_polarFourierZerothAngularKernel_tracelessHessian
    (fun p : ℝ => (p : ℂ) * f p) (Complex.continuous_ofReal.mul hf)
    (momentumMeasurePrefactor hbar : ℂ) P hbar radius (NeZero.ne hbar)
  refine h.trans ?_
  apply congrArg (fun z : ℂ => -(radius : ℂ) * (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  ring

/-- A continuous numerator preserves integrability of every finite angular moment. -/
theorem radialGreen_moment_integrable [_hbar_ne : NeZero hbar] (r : ℝ) (n : ℕ)
    (g : ℝ → ℂ) (hg : Continuous g) (hc : Continuous f) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (polarFourierAngularKernel n (p * r / hbar) * (f p * g p))) volume 0 P :=
  (Complex.continuous_ofReal.mul (((continuous_polarFourierAngularKernel n).comp
    (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop)).mul
      (hc.mul hg))).intervalIntegrable (μ := volume) 0 P

/-- A momentum-independent numerator (complex energy or mass) multiplies
the zeroth angular moment of any continuous radial profile. -/
theorem radialGreenGenerator_diagonal [NeZero hbar] (r : ℝ) (c : ℂ) :
    have _hi := radialGreen_moment_integrable f hbar P r 0
      (fun _ => c) continuous_const hf
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P,
      (p : ℂ) * (polarFourierAngularKernel 0 (p * r / hbar) * (f p * c))) =
      c * radialGreenGenerator f hbar P hf r := by
  intro hi
  have _hi₀ := radialGreen_integrable f hbar P hf r
  simp only [radialGreenGenerator]
  rw [mul_left_comm c, ← intervalIntegral.integral_const_mul c]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  ring

/-- The in-plane Dirac numerator becomes the radial derivative for the
positive Fourier phase, independently of the choice of radial profile. -/
theorem radialGreenGenerator_inPlane [NeZero hbar] (r v : ℝ) :
    have _hi := radialGreen_moment_integrable f hbar P r 1
      (fun p => ((v * p : ℝ) : ℂ)) (by fun_prop) hf
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P,
      (p : ℂ) * (polarFourierAngularKernel 1 (p * r / hbar) * (f p * ((v * p : ℝ) : ℂ)))) =
      -Complex.I * ((hbar * v : ℝ) : ℂ) * deriv (radialGreenGenerator f hbar P hf) r := by
  intro hi
  have _hi₁ := radialGreen_deriv_integrable f hbar P hf r
  have hd := radialGreenGenerator_hasDerivAt f hbar P hf r
  rw [hd.deriv, mul_left_comm (-Complex.I * ((hbar * v : ℝ) : ℂ)),
    ← intervalIntegral.integral_const_mul (-Complex.I * ((hbar * v : ℝ) : ℂ))]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [show ((v * p : ℝ) : ℂ) = ((hbar * v : ℝ) : ℂ) * ((p / hbar : ℝ) : ℂ) by
    push_cast
    field_simp [NeZero.ne hbar] ]
  ring_nf
  simp only [Complex.I_sq]
  ring

open InternalSpace in
/-- Dirac Green matrix on the signed radial axis for the positive Fourier phase.
At finite cutoff, F₀ and F₁ are the scalar generator and its radial derivative.
Taking their values separately also admits independently proved boundary moments. -/
def radialDiracGreenMatrix (z M : ℂ) (v hbar : ℝ) (F₀ F₁ : ℂ) : PauliMatrix :=
  (z * F₀) • (1 : PauliMatrix) +
    (-Complex.I * ((hbar * v : ℝ) : ℂ) * F₁) • pauliX + (M * F₀) • pauliZ

open InternalSpace in
/-- Antisymmetric products of the scalar, x and z channels of two radial Dirac
matrices. The moments and complex parameters are independent on the two sides.
The scalar-x minor uses the advanced scalar first, as in the crossed Hall trace. -/
theorem radialDiracGreenMatrix_minors (v hbar : ℝ) (eR mR fR dfR eA mA fA dfA : ℂ) :
    let R := radialDiracGreenMatrix eR mR v hbar fR dfR
    let A := radialDiracGreenMatrix eA mA v hbar fA dfA
    let sR := pauliScalarCoefficient R
    let sA := pauliScalarCoefficient A
    let xR := pauliVectorCoefficient R .x
    let xA := pauliVectorCoefficient A .x
    let zR := pauliVectorCoefficient R .z
    let zA := pauliVectorCoefficient A .z
    (sR * zA - sA * zR =
      (eR * mA - eA * mR) * fR * fA) ∧
    (xR * zA - zR * xA =
      (-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        (mA * dfR * fA - mR * fR * dfA)) ∧
    (sA * xR - sR * xA =
      (-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        (eA * fA * dfR - eR * fR * dfA)) := by
  dsimp only
  simp only [pauliScalarCoefficient_eq_entries, pauliVectorCoefficient_eq_entries]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [radialDiracGreenMatrix, pauliX, pauliZ, Matrix.one_apply] <;> ring

end

end QuantumTheory.Models.MassiveDirac
