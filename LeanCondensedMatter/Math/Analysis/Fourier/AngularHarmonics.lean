import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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

/-- Bilinear angular projection for the Cartesian `xy` response under a planar
rotation. The constant angular coefficient is the antisymmetric part of the
radial rank-two trace tensor, not its `xy` entry alone. -/
def rotatedTensorXY
    (tensor : Fin 2 → Fin 2 → ℂ) : AngularHarmonicCoefficients ℂ :=
  { constant := (tensor 0 1 - tensor 1 0) / 2
    firstCosine := 0
    firstSine := 0
    secondCosine := (tensor 0 1 + tensor 1 0) / 2
    secondMixed := tensor 0 0 - tensor 1 1 }

/-- A rotated `xy` rank-two tensor contains only the constant and second
angular harmonics. Its angular average projects onto the antisymmetric
`xy-yx` sector. -/
theorem eval_rotatedTensorXY
    (tensor : Fin 2 → Fin 2 → ℂ) (angle : ℝ) :
    (rotatedTensorXY tensor).eval angle =
      (((Real.cos angle : ℝ) : ℂ) ^ 2) * tensor 0 1 -
        (((Real.sin angle : ℝ) : ℂ) ^ 2) * tensor 1 0 +
        (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
          (tensor 0 0 - tensor 1 1) := by
  have htrig :
      (((Real.sin angle : ℝ) : ℂ) ^ 2) +
        (((Real.cos angle : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq angle
  simp only [rotatedTensorXY,
    AngularHarmonicCoefficients.eval, smul_eq_mul, mul_zero,
    add_zero]
  linear_combination -((tensor 0 1 - tensor 1 0) / 2) * htrig

end AngularHarmonicCoefficients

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
  simp only [intervalIntegral.integral_smul_const, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  simp [integral_cos_sq_sub_sin_sq, mul_comm (Real.cos _) (Real.sin _)]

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
  repeat' rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_const_mul]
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

/-- Scalar multiplication commutes with the normalized circle mean. -/
theorem circleMean_const_mul (a : ℝ) (f : ℝ → ℝ) :
    circleMean (fun θ => a * f θ) = a * circleMean f := by
  rw [circleMean, intervalIntegral.integral_const_mul, mul_div_assoc, ← circleMean]

/-- The normalized full-period mean of a periodic profile is invariant under translation. -/
theorem circleMean_comp_add_right {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    circleMean (fun θ => f (θ + a)) = circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) a]
  simpa only [zero_add, hf.intervalIntegral_add_eq a 0]

/-- The difference of a periodic profile and its translate has zero mean. -/
theorem circleMean_translate_sub_eq_zero {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    circleMean (fun θ => f (θ + a) - f θ) = 0 := by
  have hshift : Continuous (fun θ => f (θ + a)) := by fun_prop
  rw [circleMean, intervalIntegral.integral_sub (hshift.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), sub_div, ← circleMean, ← circleMean,
    circleMean_comp_add_right hp, sub_self]

/-- The normalized circle mean commutes with real linear combinations of
profiles integrable on the integration interval. -/
theorem circleMean_linearCombination (a b : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    circleMean (fun θ => a * f θ + b * g θ) = a * circleMean f + b * circleMean g := by
  simp only [circleMean, intervalIntegral.integral_add (hf.const_mul a) (hg.const_mul b),
    intervalIntegral.integral_const_mul, add_div, mul_div_assoc]

/-- The normalized quadratic cosine moment. -/
theorem circleMean_quadraticCosine (a b c : ℝ) :
    circleMean (fun θ => a + b * Real.cos θ + c * Real.cos θ ^ 2) = a + c / 2 := by
  unfold circleMean
  rw [integral_quadratic_cos_zero_two_pi]
  field_simp [ne_of_gt Real.pi_pos]

/-- Mean square of a Cartesian projection on the circle. -/
theorem circleMean_mul_cos_sq (a : ℝ) :
    circleMean (fun θ => (a * Real.cos θ) ^ 2) = a ^ 2 / 2 := by
  simpa only [mul_pow, zero_mul, zero_add] using circleMean_quadraticCosine 0 0 (a ^ 2)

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


/-- A uniform bound on the angular field controls all five coefficients. The
mixed second harmonic uses the `sin θ cos θ` (not `sin 2θ`) convention. -/
theorem AngularHarmonicCoefficients.norm_sum_le_of_eval (c : AngularHarmonicCoefficients ℂ)
    (M : ℝ) (h : ∀ θ, ‖c.eval θ‖ ≤ M) :
    ‖c.constant‖ + ‖c.firstCosine‖ + ‖c.firstSine‖ +
      2 * ‖c.secondCosine‖ + ‖c.secondMixed‖ ≤ 9 * M := by
  let a := c.eval 0
  let b := c.eval Real.pi
  let d := c.eval (Real.pi/2)
  let e := c.eval (-(Real.pi/2))
  have hax : a = c.constant + c.firstCosine + c.secondCosine := by simp [a, AngularHarmonicCoefficients.eval]
  have hbx : b = c.constant - c.firstCosine + c.secondCosine := by simp [b, AngularHarmonicCoefficients.eval, sub_eq_add_neg]
  have hdy : d = c.constant + c.firstSine - c.secondCosine := by simp [d, AngularHarmonicCoefficients.eval, sub_eq_add_neg]
  have hey : e = c.constant - c.firstSine - c.secondCosine := by simp [e, AngularHarmonicCoefficients.eval, sub_eq_add_neg]
  have h2 (u v w : ℂ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : 2 * w = u - v) : ‖w‖ ≤ M := by
    have hn := (congrArg norm hw).le.trans ((norm_sub_le u v).trans (add_le_add hu hv))
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  have h4 (w : ℂ) (hw : 4 * w = a+b+d+e ∨ 4 * w = (a+b)-(d+e)) : ‖w‖ ≤ M := by
    have hab := (norm_add_le a b).trans (add_le_add (h 0) (h Real.pi))
    have hde := (norm_add_le d e).trans (add_le_add (h _) (h _))
    have hn : ‖4*w‖ ≤ (M+M)+(M+M) := by
      rcases hw with hp | hm
      · rw [hp, add_assoc (a+b)]
        exact (norm_add_le _ _).trans (add_le_add hab hde)
      · rw [hm]
        exact (norm_sub_le _ _).trans (add_le_add hab hde)
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith
  have hx := h2 a b c.firstCosine (h _) (h _) (by rw [hax,hbx]; ring)
  have hy := h2 d e c.firstSine (h _) (h _) (by rw [hdy,hey]; ring)
  have hc := h4 c.constant (Or.inl (by rw [hax,hbx,hdy,hey]; ring))
  have hz := h4 c.secondCosine (Or.inr (by rw [hax,hbx,hdy,hey]; ring))
  let t := Real.pi/4
  have hsum : c.secondMixed = c.eval t + c.eval (t+Real.pi) - 2*c.constant := by
    have hs : (((Real.sin t : ℝ) : ℂ) ^ 2) = (1/2 : ℂ) := by
      have hv : Real.sin t ^ 2 = 1/2 := by
        rw [show Real.sin t = Real.sqrt 2 / 2 from Real.sin_pi_div_four]
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [← Complex.ofReal_pow, hv]
      norm_num
    have hcs : Real.cos t = Real.sin t := by simp [t, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp only [AngularHarmonicCoefficients.eval, Real.sin_add_pi, Real.cos_add_pi, hcs, Complex.ofReal_neg, smul_eq_mul]
    linear_combination -(2 * c.secondMixed) * hs
  have hm : ‖c.secondMixed‖ ≤ 4*M := by
    rw [hsum]
    have hn := (norm_sub_le (c.eval t + c.eval (t+Real.pi)) (2*c.constant)).trans
      (add_le_add (norm_add_le _ _) (le_refl _))
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith [h t,h (t + Real.pi)]
  linarith


end

end AngularHarmonics
