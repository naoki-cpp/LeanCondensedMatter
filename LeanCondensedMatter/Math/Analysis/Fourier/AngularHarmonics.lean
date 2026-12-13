import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Full-angle harmonic integrals

Model-independent real- and complex-valued trigonometric integrals. Constant, first, and
second harmonics share one coefficient representation suitable for scalars, matrices, or bounded
operators. Normalized circle means and the ordinary full-angle integration laws are independent of physical momentum
measures and Fourier phases.
-/

namespace AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval

/-- Coefficients of the constant, first, and second polar-angle harmonics used by harmonic decompositions. The value type is generic so the same decomposition can describe scalars, matrices, or
bounded operators. -/
structure AngularHarmonicCoefficients (E : Type*) where
  /-- Constant angular harmonic. -/
  constant : E
  /-- First cosine angular harmonic. -/
  firstCosine : E
  /-- First sine angular harmonic. -/
  firstSine : E
  /-- Second cosine harmonic `cos² θ - sin² θ`. -/
  secondCosine : E
  /-- Mixed second harmonic `cos θ sin θ`. -/
  secondMixed : E

namespace AngularHarmonicCoefficients

/-- Evaluate constant, first, and second angular-harmonic coefficients at angle `θ`. -/
def eval {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (coefficients : AngularHarmonicCoefficients E) (θ : ℝ) : E :=
  coefficients.constant +
    ((Real.cos θ : ℝ) : ℂ) • coefficients.firstCosine +
    ((Real.sin θ : ℝ) : ℂ) • coefficients.firstSine +
    ((((Real.cos θ : ℝ) : ℂ) ^ 2) - (((Real.sin θ : ℝ) : ℂ) ^ 2)) •
      coefficients.secondCosine +
    (((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • coefficients.secondMixed

/-- Apply a linear map to all angular harmonic coefficients. -/
def map {E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (coefficients : AngularHarmonicCoefficients E) (f : E →ₗ[ℂ] F) :
    AngularHarmonicCoefficients F :=
  ⟨f coefficients.constant, f coefficients.firstCosine, f coefficients.firstSine,
    f coefficients.secondCosine, f coefficients.secondMixed⟩

/-- Linear maps commute with evaluation of the angular decomposition. -/
theorem eval_map {E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (coefficients : AngularHarmonicCoefficients E) (f : E →ₗ[ℂ] F) (θ : ℝ) :
    (coefficients.map f).eval θ = f (coefficients.eval θ) := by
  simp [map, eval]

end AngularHarmonicCoefficients

/-- Full-angle integral of the complexified first cosine harmonic. -/
private theorem integral_complex_cos_zero_two_pi :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ((Real.cos θ : ℝ) : ℂ)) = 0 := by
  simpa using
    (@intervalIntegral.integral_ofReal (0 : ℝ) (2 * Real.pi) volume Real.cos)

/-- Full-angle integral of the complexified first sine harmonic. -/
private theorem integral_complex_sin_zero_two_pi :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), ((Real.sin θ : ℝ) : ℂ)) = 0 := by
  simpa using
    (@intervalIntegral.integral_ofReal (0 : ℝ) (2 * Real.pi) volume Real.sin)

/-- The complexified second cosine harmonic integrates to zero over a full polar angle. -/
private theorem integral_complex_cos_sq_sub_sin_sq_zero_two_pi :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos θ : ℂ) ^ 2) - ((Real.sin θ : ℂ) ^ 2)) = 0 := by
  have hreal :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0 := by
    rw [integral_cos_sq_sub_sin_sq]
    simp
  simpa only [Complex.ofReal_zero, Complex.ofReal_sub, Complex.ofReal_pow] using
    (@intervalIntegral.integral_ofReal (0 : ℝ) (2 * Real.pi) volume
      (fun θ : ℝ => Real.cos θ ^ 2 - Real.sin θ ^ 2)).trans
        (congrArg (fun x : ℝ => (x : ℂ)) hreal)

/-- The complexified mixed second harmonic integrates to zero over a full polar angle. -/
private theorem integral_complex_cos_mul_sin_zero_two_pi :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) = 0 := by
  have hreal :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ) = 0 := by
    simpa using
      (integral_sin_pow_mul_cos_pow_odd (a := (0 : ℝ)) (b := 2 * Real.pi) 1 0)
  simpa only [Complex.ofReal_zero, Complex.ofReal_mul, mul_comm] using
    (@intervalIntegral.integral_ofReal (0 : ℝ) (2 * Real.pi) volume
      (fun θ : ℝ => Real.sin θ * Real.cos θ)).trans
        (congrArg (fun x : ℝ => (x : ℂ)) hreal)

/-- Ordinary full-angle integration of the canonical constant/first/second harmonic decomposition.
All nonconstant channels vanish. -/
theorem AngularHarmonicCoefficients.integral_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (coefficients : AngularHarmonicCoefficients E) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), coefficients.eval θ) =
      (2 * Real.pi : ℝ) • coefficients.constant := by
  unfold AngularHarmonicCoefficients.eval
  repeat' rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const,
    integral_complex_cos_zero_two_pi,
    integral_complex_sin_zero_two_pi,
    integral_complex_cos_sq_sub_sin_sq_zero_two_pi,
    integral_complex_cos_mul_sin_zero_two_pi]
  simp

/-- Full angular projection inside an arbitrary weighted radial interval integral.
Only the constant harmonic survives, with no assumptions on the radial weight or
coefficients beyond those used by ordinary interval integration. -/
theorem AngularHarmonicCoefficients.intervalIntegral_weighted_integral_eval
    (a b : ℝ) (weight : ℝ → ℂ)
    (coefficients : ℝ → AngularHarmonicCoefficients ℂ) :
    (∫ radius in a..b,
        ∫ angle in (0 : ℝ)..(2 * Real.pi),
          weight radius * (coefficients radius).eval angle) =
      (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in a..b, weight radius * (coefficients radius).constant := by
  calc
    _ = ∫ radius in a..b,
          (((2 * Real.pi : ℝ) : ℂ)) *
            (weight radius * (coefficients radius).constant) := by
      apply intervalIntegral.integral_congr
      intro radius _
      dsimp only
      rw [intervalIntegral.integral_const_mul, (coefficients radius).integral_eval]
      simp; ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- Full-angle integral of a real quadratic polynomial in the first cosine harmonic. -/
theorem integral_quadratic_cos_zero_two_pi (a b c : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      a + b * Real.cos θ + c * Real.cos θ ^ 2) =
      2 * Real.pi * a + Real.pi * c := by
  have hconst : IntervalIntegrable (fun _θ : ℝ => a) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable 0 (2 * Real.pi)
  have hcos : IntervalIntegrable (fun θ : ℝ => b * Real.cos θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  have hcosSq : IntervalIntegrable
      (fun θ : ℝ => c * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hconst.add hcos) hcosSq,
    intervalIntegral.integral_add hconst hcos,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos]
  have hcosSqIntegral :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
    simpa using (integral_cos_sq (a := (0 : ℝ)) (b := 2 * Real.pi))
  rw [hcosSqIntegral]
  simp
  ring


/-- An integrand antisymmetric under reflection about the midpoint of a
full circle has vanishing integral. This is independent of Fourier phases. -/
theorem integral_fullPeriod_eq_zero_of_reflection_neg
    {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → 𝕜) (hneg : ∀ θ, f (2 * Real.pi - θ) = -f θ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ) = 0 := by
  have hsub :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - θ)) =
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ := by
    simpa using
      (intervalIntegral.integral_comp_sub_left
        (f := f) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi))
  have hflip :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - θ)) =
        -(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f θ) := by
    simp_rw [hneg, intervalIntegral.integral_neg]
  exact CharZero.neg_eq_self_iff.mp (hflip.symm.trans hsub)

/-- Normalized mean over one full circle. -/
def circleMean (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

/-- The normalized quadratic cosine moment. -/
theorem circleMean_quadraticCosine (a b c : ℝ) :
    circleMean (fun θ => a + b * Real.cos θ + c * Real.cos θ ^ 2) = a + c / 2 := by
  unfold circleMean
  rw [integral_quadratic_cos_zero_two_pi]
  field_simp [ne_of_gt Real.pi_pos]

/-- The first cosine harmonic has zero mean. -/
theorem circleMean_affineCosine (a b : ℝ) :
    circleMean (fun θ => a + b * Real.cos θ) = a := by
  simpa only [zero_mul, add_zero, zero_div] using circleMean_quadraticCosine a b 0

/-- The normalized mean of a product of two affine cosine harmonics. -/
theorem circleMean_mul_affineCosine (a b c d : ℝ) :
    circleMean (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      a * c + b * d / 2 := by
  have h : (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      fun θ => a * c + (a * d + b * c) * Real.cos θ + b * d * Real.cos θ ^ 2 := by
    funext θ
    ring
  rw [h, circleMean_quadraticCosine]

end

end AngularHarmonics
