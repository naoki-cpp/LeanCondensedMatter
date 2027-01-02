import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial Fourier transform in two-dimensional physical momentum

For a continuous radial profile, the positive phase uses the angular integral
`2π J₀(p r / ℏ)` and the measure `d²p / (2πℏ)²`. The finite endpoint is
independent of any parameters of the profile. At fixed endpoint the transform
is complex-linear on continuous profiles. The first derivative and the
traceless Hessian therefore apply directly to profile differences, including
at zero signed radius.
-/

namespace QuantumTheory.Transport

noncomputable section

open PolarRadialKernels MeasureTheory
open scoped Interval ComplexConjugate

variable (f : ℝ → ℂ) (hbar P : ℝ) (hf : Continuous f)

include hf in
theorem continuous_radialFourierIntegrand [_hbar_ne : NeZero hbar] (r : ℝ) :
    Continuous (fun p : ℝ => (p : ℂ) * f p *
      polarFourierAngularKernel 0 (p * r / hbar)) :=
  (Complex.continuous_ofReal.mul hf).mul
    ((continuous_polarFourierAngularKernel 0).comp
      (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop))

include hf in
theorem intervalIntegrable_radialFourierDeriv [_hbar_ne : NeZero hbar] (r : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * f p *
      (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) volume 0 P :=
  ((Complex.continuous_ofReal.mul hf).mul
      ((show Continuous (fun p : ℝ => Complex.I * ((p / hbar : ℝ) : ℂ)) by fun_prop).mul
        ((continuous_polarFourierAngularKernel 1).comp
          (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop)))).intervalIntegrable (μ := volume) 0 P

/-- Finite radial inverse Fourier transform with the positive momentum-to-position phase. -/
def radialFourierTransform (hbar : ℝ) [NeZero hbar] (P : ℝ) : C(ℝ, ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  have hi (g : C(ℝ, ℂ)) (r : ℝ) :=
    (continuous_radialFourierIntegrand g hbar g.continuous r).intervalIntegrable (μ := volume) 0 P
  let F (g : C(ℝ, ℂ)) (r : ℝ) : ℂ :=
    have _hi := hi g r
    (momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
      (p : ℂ) * g p * polarFourierAngularKernel 0 (p * r / hbar)
  { toFun := F
    map_add' := by
      intro g k
      funext r
      have _hi := hi (g + k) r
      simp only [F, Pi.add_apply, ContinuousMap.add_apply, mul_add, add_mul]
      rw [intervalIntegral.integral_add (hi g r) (hi k r), mul_add]
    map_smul' := by
      intro c g
      funext r
      have _hi := hi (c • g) r
      have _hg := hi g r
      change F (c • g) r = c * F g r
      simp only [F, ContinuousMap.smul_apply, smul_eq_mul]
      rw [mul_left_comm c, ← intervalIntegral.integral_const_mul c]
      apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
      apply intervalIntegral.integral_congr
      intro p _
      ring }

theorem radialFourierTransform_apply [NeZero hbar] (r : ℝ) :
    have _hi := (continuous_radialFourierIntegrand f hbar hf r).intervalIntegrable (μ := volume) 0 P
    radialFourierTransform hbar P ⟨f, hf⟩ r =
      (momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
        (p : ℂ) * f p * polarFourierAngularKernel 0 (p * r / hbar) := by
  intro hi
  rfl

/-- Conjugate profiles give conjugate transforms since the zeroth angular kernel is real. -/
theorem radialFourierTransform_conj [NeZero hbar] (r : ℝ) (g : ℝ → ℂ)
    (hg : Continuous g) (hfg : ∀ p, conj (f p) = g p) :
    conj (radialFourierTransform hbar P ⟨f, hf⟩ r) = radialFourierTransform hbar P ⟨g, hg⟩ r := by
  have hc := continuous_radialFourierIntegrand f hbar hf r
  have _hi := hc.intervalIntegrable (μ := volume) 0 P
  have _hg := (continuous_radialFourierIntegrand g hbar hg r).intervalIntegrable (μ := volume) 0 P
  have _hconj : IntervalIntegrable (fun p : ℝ => conj ((p : ℂ) * f p *
      polarFourierAngularKernel 0 (p * r / hbar))) volume 0 P :=
    (Complex.continuous_conj.comp hc).intervalIntegrable _ _
  simp only [radialFourierTransform_apply]
  rw [map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  simp only [map_mul, Complex.conj_ofReal, hfg, polarFourierAngularKernel_conj, pow_zero, one_mul]

/-- Differentiation of the zeroth angular moment gives the first angular moment. -/
theorem radialFourierTransform_hasDerivAt [NeZero hbar] (r : ℝ) :
    have _hi := intervalIntegrable_radialFourierDeriv f hbar P hf r
    HasDerivAt (radialFourierTransform hbar P ⟨f, hf⟩)
      ((momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..P,
        (p : ℂ) * f p *
          (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar))) r := by
  intro hi
  have _hi₀ := (continuous_radialFourierIntegrand f hbar hf r).intervalIntegrable (μ := volume) 0 P
  exact (hasDerivAt_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) * f p)
    (Complex.continuous_ofReal.mul hf) P hbar r).const_mul (momentumMeasurePrefactor hbar : ℂ)

/-- Subtraction on the underlying profiles commutes with the transform. -/
theorem radialFourierTransform_sub [NeZero hbar] (g : ℝ → ℂ) (hg : Continuous g) :
    radialFourierTransform hbar P ⟨f - g, hf.sub hg⟩ =
      radialFourierTransform hbar P ⟨f, hf⟩ - radialFourierTransform hbar P ⟨g, hg⟩ := by
  have h : (⟨f - g, hf.sub hg⟩ : C(ℝ, ℂ)) = ⟨f, hf⟩ - ⟨g, hg⟩ :=
    ContinuousMap.ext fun _ => rfl
  rw [h, map_sub]

/-- Differentiating a transformed difference gives the difference of radial derivatives. -/
theorem deriv_radialFourierTransform_sub [NeZero hbar] (g : ℝ → ℂ) (hg : Continuous g) :
    have _hf (r : ℝ) := (radialFourierTransform_hasDerivAt f hbar P hf r).differentiableAt
    have _hg (r : ℝ) := (radialFourierTransform_hasDerivAt g hbar P hg r).differentiableAt
    have _hd (r : ℝ) := (radialFourierTransform_hasDerivAt _ hbar P (hf.sub hg) r).differentiableAt
    deriv (radialFourierTransform hbar P ⟨f - g, hf.sub hg⟩) =
      deriv (radialFourierTransform hbar P ⟨f, hf⟩) - deriv (radialFourierTransform hbar P ⟨g, hg⟩) := by
  intro hdf hdg hd
  rw [radialFourierTransform_sub f hbar P hf g hg]
  funext r
  exact deriv_sub (hdf r) (hdg r)

/-- Second radial derivative, including the zeroth and second angular harmonics. -/
theorem radialFourierTransform_hasDerivAt_deriv [NeZero hbar] (radius : ℝ) :
    have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel n).comp (by fun_prop)
    have hq : Continuous (fun p : ℝ => ((p / hbar : ℝ) : ℂ)) := by fun_prop
    have _hi := (((Complex.continuous_ofReal.mul hf).mul (continuous_const.mul hq :
      Continuous (fun p => Complex.I * ((p / hbar : ℝ) : ℂ)))).mul
      (hq.mul (((hk 0).add (hk 2)).const_mul (Complex.I / 2)))).intervalIntegrable
      (μ := volume) 0 P
    HasDerivAt (deriv (radialFourierTransform hbar P ⟨f, hf⟩))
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
  have _hi₀ (r : ℝ) := (continuous_radialFourierIntegrand f hbar hf r).intervalIntegrable (μ := volume) 0 P
  exact hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) * f p) (Complex.continuous_ofReal.mul hf)
    (momentumMeasurePrefactor hbar : ℂ) P hbar radius

/-- The signed-radius form of the traceless Hessian needs no division by radius. -/
theorem radialFourierTransform_tracelessHessian [NeZero hbar] (radius : ℝ) :
    have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 2 (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel 2).comp (by fun_prop)
    have _hi := (((Complex.continuous_ofReal.pow 3).mul hk).mul hf).intervalIntegrable
      (μ := volume) 0 P
    have _hd₁ := (radialFourierTransform_hasDerivAt f hbar P hf radius).differentiableAt
    have _hd := (radialFourierTransform_hasDerivAt_deriv f hbar P hf radius).differentiableAt
    (hbar : ℂ) ^ 2 *
      ((radius : ℂ) * deriv (deriv (radialFourierTransform hbar P ⟨f, hf⟩)) radius -
        deriv (radialFourierTransform hbar P ⟨f, hf⟩) radius) =
      -(radius : ℂ) * (momentumMeasurePrefactor hbar : ℂ) *
        ∫ p in (0 : ℝ)..P, (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar) * f p := by
  intro hk hi hd₁ hd
  have _hfirst := ((hasDerivAt_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hf) P hbar radius).const_mul
      (momentumMeasurePrefactor hbar : ℂ)).differentiableAt
  have _hsecond := (hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hf) (momentumMeasurePrefactor hbar : ℂ)
      P hbar radius).differentiableAt
  have _hi₀ (r : ℝ) := (continuous_radialFourierIntegrand f hbar hf r).intervalIntegrable (μ := volume) 0 P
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
theorem intervalIntegrable_radialFourierMoment [_hbar_ne : NeZero hbar] (r : ℝ) (n : ℕ)
    (g : ℝ → ℂ) (hg : Continuous g) (hc : Continuous f) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (polarFourierAngularKernel n (p * r / hbar) * (f p * g p))) volume 0 P :=
  (Complex.continuous_ofReal.mul (((continuous_polarFourierAngularKernel n).comp
    (show Continuous (fun p : ℝ => p * r / hbar) by fun_prop)).mul
      (hc.mul hg))).intervalIntegrable (μ := volume) 0 P

/-- A constant multiplier factors out of the zeroth angular moment. -/
theorem radialFourierTransform_const_moment [NeZero hbar] (r : ℝ) (c : ℂ) :
    have _hi := intervalIntegrable_radialFourierMoment f hbar P r 0
      (fun _ => c) continuous_const hf
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P,
      (p : ℂ) * (polarFourierAngularKernel 0 (p * r / hbar) * (f p * c))) =
      c * radialFourierTransform hbar P ⟨f, hf⟩ r := by
  intro hi
  have _hi₀ := (continuous_radialFourierIntegrand f hbar hf r).intervalIntegrable (μ := volume) 0 P
  simp only [radialFourierTransform_apply]
  rw [mul_left_comm c, ← intervalIntegral.integral_const_mul c]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  ring

/-- The first harmonic weighted by `v p` is the scaled radial derivative. -/
theorem radialFourierTransform_linear_moment [NeZero hbar] (r v : ℝ) :
    have _hi := intervalIntegrable_radialFourierMoment f hbar P r 1
      (fun p => ((v * p : ℝ) : ℂ)) (by fun_prop) hf
    (momentumMeasurePrefactor hbar : ℂ) * (∫ p in (0 : ℝ)..P,
      (p : ℂ) * (polarFourierAngularKernel 1 (p * r / hbar) * (f p * ((v * p : ℝ) : ℂ)))) =
      -Complex.I * ((hbar * v : ℝ) : ℂ) * deriv (radialFourierTransform hbar P ⟨f, hf⟩) r := by
  intro hi
  have _hi₁ := intervalIntegrable_radialFourierDeriv f hbar P hf r
  have hd := radialFourierTransform_hasDerivAt f hbar P hf r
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

theorem continuous_firstHarmonicRadialWeight (radius hbar : ℝ) [NeZero hbar] :
    Continuous (fun p : ℝ => (p : ℂ) ^ 2 * polarFourierAngularKernel 1 (p * radius / hbar)) :=
  (Complex.continuous_ofReal.pow 2).mul
    ((continuous_polarFourierAngularKernel 1).comp
      ((continuous_id.mul continuous_const).div continuous_const fun _ => NeZero.ne hbar))

/-- Restoring the Fourier scale gives the first harmonic with radial weight `p²`. -/
theorem radialFourierTransform_scaled_deriv [NeZero hbar] (r : ℝ) :
    have _hi := ((continuous_firstHarmonicRadialWeight r hbar).mul hf).intervalIntegrable (μ := volume) 0 P
    have _hd := (radialFourierTransform_hasDerivAt f hbar P hf r).differentiableAt
    (hbar : ℂ) * deriv (radialFourierTransform hbar P ⟨f, hf⟩) r =
      Complex.I * (momentumMeasurePrefactor hbar : ℂ) *
        ∫ p in (0 : ℝ)..P, (p : ℂ) ^ 2 * polarFourierAngularKernel 1 (p * r / hbar) * f p := by
  intro hi hd
  have _hi₁ := intervalIntegrable_radialFourierMoment f hbar P r 1
    (fun p => ((1 * p : ℝ) : ℂ)) (by fun_prop) hf
  have h := radialFourierTransform_linear_moment f hbar P hf r 1
  calc
    _ = Complex.I * (-Complex.I * ((hbar * 1 : ℝ) : ℂ) * deriv (radialFourierTransform hbar P ⟨f, hf⟩) r) := by
      rw [mul_one, ← mul_assoc, ← mul_assoc, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_mul]
    _ = _ := by
      rw [← h, ← mul_assoc]
      apply congrArg (fun z : ℂ => Complex.I * (momentumMeasurePrefactor hbar : ℂ) * z)
      apply intervalIntegral.integral_congr
      intro p _
      simp only [one_mul]
      ring

end

end QuantumTheory.Transport
