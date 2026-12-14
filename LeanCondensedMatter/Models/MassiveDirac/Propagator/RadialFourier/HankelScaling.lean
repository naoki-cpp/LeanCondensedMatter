import LeanCondensedMatter.Models.MassiveDirac.Propagator.RadialFourier.BesselJ
import LeanCondensedMatter.Models.MassiveDirac.Propagator.RadialFourier.HankelReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.RCLike.Sqrt

set_option linter.style.header false

/-!
# Velocity scaling of the fixed-center UV Fourier resolvent

The radial Fourier resolvent at general nonzero velocity reduces to
the corresponding integral at unit velocity and spectral center
`center / v²`. The scaling holds for the regulated Fourier integral
at finite cutoff and for its ultraviolet limit.
The upper-half-plane transform reduces to a unit-velocity resolvent
problem, without requiring a contour integral or special-function identity.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- Removing the velocity scale from the *finite-cutoff* resolvent
radial Fourier integral is an exact algebraic identity. -/
theorem massiveDiracRadialBesselJ_integral_scale_velocity
    (v c b : ℝ) (center : ℂ) (hv : v ≠ 0) :
    (∫ p in (0 : ℝ)..b,
      (p : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) *
          Complex.besselJ 0 ((p * c : ℝ) : ℂ)) *
        (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      ((v : ℂ) ^ 2)⁻¹ *
        (∫ p in (0 : ℝ)..b,
          (p : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ) *
              Complex.besselJ 0 ((p * c : ℝ) : ℂ)) *
            (center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ))⁻¹) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hden :
      center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) =
        (v : ℂ) ^ 2 * (center / (v : ℂ) ^ 2 - ((p ^ 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp [hvC]
  dsimp only
  rw [hden, mul_inv_rev]
  ring

/-- Nonreal spectral centers stay nonreal when divided by a
nonzero real squared velocity; the sign of their imaginary part is
also preserved. -/
theorem massiveDiracRadial_center_div_velocity_sq_im
    (v : ℝ) (center : ℂ) :
    (center / (v : ℂ) ^ 2).im = center.im / v ^ 2 := by
  rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by norm_cast]
  exact Complex.div_ofReal_im center (v ^ 2)

/-- The UV Fourier value at arbitrary nonzero real velocity is
the unit-velocity UV value at rescaled quadratic spectral center.
Both UV values are defined as limits of the same cutoff integral,
so no interchange of limits or arbitrary power-series evaluation
is required. -/
theorem massiveDiracRadialFourierUVCenter_scale_velocity
    (v c : ℝ) (center : ℂ) (hv : v ≠ 0) (hc : c ≠ 0)
    (hcenter : center.im ≠ 0) :
    massiveDiracRadialFourierUVCenter v c center =
      ((v : ℂ) ^ 2)⁻¹ *
        massiveDiracRadialFourierUVCenter 1 c (center / (v : ℂ) ^ 2) := by
  have hcenter' :
      (center / (v : ℂ) ^ 2).im ≠ 0 := by
    rw [massiveDiracRadial_center_div_velocity_sq_im]
    exact div_ne_zero hcenter (pow_ne_zero 2 hv)
  have hvel := massiveDiracRadialFourier_tendsto_uvValue_center
    v c center hv hc hcenter
  have hunit := massiveDiracRadialFourier_tendsto_uvValue_center
    1 c (center / (v : ℂ) ^ 2) one_ne_zero hc hcenter'
  apply tendsto_nhds_unique hvel
  refine (hunit.const_mul (((v : ℂ) ^ 2)⁻¹)).congr' (Filter.Eventually.of_forall ?_)
  intro b
  simpa only [one_pow, one_mul, polarFourierZerothAngularKernel_eq_besselJ] using
    (massiveDiracRadialBesselJ_integral_scale_velocity v c b center hv).symm

open scoped ComplexOrder

/-- The outgoing candidate scales with velocity exactly as the
original Fourier resolvent does, including the principal square root
and logarithmic Y₀ branch (DLMF 4.2.28, 10.4.3). At zero velocity
or zero argument this is only an identity of totalized expressions,
not a value for the singular Fourier integral. -/
theorem massiveDiracRadialOutgoingHankelCandidate_scale_velocity
    (v c : ℝ) (center : ℂ) :
    massiveDiracRadialOutgoingHankelCandidate v c center =
      ((v : ℂ) ^ 2)⁻¹ *
        massiveDiracRadialOutgoingHankelCandidate
          1 c (center / (v : ℂ) ^ 2) := by
  have hsqrt : Complex.sqrt (center / (v : ℂ) ^ 2) = Complex.sqrt center / (|v| : ℝ) := by
    have hn : 0 ≤ (v ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    have harg : center.arg + (((v ^ 2)⁻¹ : ℝ) : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hn, add_zero]
      exact ⟨Complex.neg_pi_lt_arg center, Complex.arg_le_pi center⟩
    rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.sqrt,
      Complex.mul_cpow harg]
    change Complex.sqrt center * Complex.sqrt (((v ^ 2)⁻¹ : ℝ) : ℂ) = _
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hn), Complex.ofReal_re,
      Real.sqrt_inv, Real.sqrt_sq_eq_abs, Complex.ofReal_inv, div_eq_mul_inv]
  have harg : massiveDiracRadialHankelArgument 1 c (center / (v : ℂ) ^ 2) =
      massiveDiracRadialHankelArgument v c center := by
    simp only [massiveDiracRadialHankelArgument, hsqrt, abs_one, div_one, Complex.ofReal_div]
    ring
  unfold massiveDiracRadialOutgoingHankelCandidate
  rw [harg]
  simp only [div_eq_mul_inv, Complex.ofReal_one, inv_one, one_pow, mul_one]
  ring

/-- The whole upper-half-plane Fourier–Hankel identification is a
unit-velocity problem: one proof at velocity 1 implies it at all
nonzero real velocities, by exact Fourier scaling and principal-branch
compatibility. This does **not** prove the unit-velocity hypothesis. -/
theorem massiveDiracUpperHalfPlaneHankelTransform_of_unitVelocity
    (v : ℝ) (hv : v ≠ 0)
    (hunit : MassiveDiracUpperHalfPlaneHankelTransform 1) :
    MassiveDiracUpperHalfPlaneHankelTransform v := by
  refine ⟨hv, ?_⟩
  intro radius center hr him
  have hnormalized : 0 < (center / (v : ℂ) ^ 2).im := by
    rw [massiveDiracRadial_center_div_velocity_sq_im]
    exact div_pos him (sq_pos_of_ne_zero hv)
  rw [massiveDiracRadialFourierUVCenter_scale_velocity v radius center hv hr.ne' him.ne',
    massiveDiracRadialOutgoingHankelCandidate_scale_velocity v radius center,
    hunit.2 radius (center / (v : ℂ) ^ 2) hr hnormalized]

end

end QuantumTheory.Models.MassiveDirac
