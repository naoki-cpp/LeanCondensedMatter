import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalAverage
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

/-- Trigonometric polynomial of degree at most n, with mode k+1 at index k.
The constant is the mean, and both trigonometric coefficients use unit amplitude. -/
structure TrigPolynomial (n : ℕ) (E : Type*) where
  /-- Mean value over a full period. -/
  constant : E
  /-- Coefficients of cos((k + 1)θ). -/
  cosine : Fin n → E
  /-- Coefficients of sin((k + 1)θ). -/
  sine : Fin n → E

namespace TrigPolynomial

variable {n : ℕ} {E F : Type*}

/-- Evaluate the finite real Fourier expansion with complex-module coefficients. -/
def eval [AddCommMonoid E] [Module ℂ E] (p : TrigPolynomial n E) (θ : ℝ) : E :=
  p.constant + ∑ k : Fin n,
    ((Real.cos ((k.val + 1 : ℕ) * θ) : ℂ) • p.cosine k +
      (Real.sin ((k.val + 1 : ℕ) * θ) : ℂ) • p.sine k)

/-- Apply a linear map coefficientwise. -/
def map [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (p : TrigPolynomial n E) (f : E →ₗ[ℂ] F) : TrigPolynomial n F :=
  ⟨f p.constant, f ∘ p.cosine, f ∘ p.sine⟩

/-- A linear map commutes with evaluation in every degree. -/
theorem eval_map [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (p : TrigPolynomial n E) (f : E →ₗ[ℂ] F) (θ : ℝ) :
    (p.map f).eval θ = f (p.eval θ) := by
  simp [map, eval]

/-- Cartesian expansion for quadratic angular responses. -/
theorem eval_two [AddCommMonoid E] [Module ℂ E] (p : TrigPolynomial 2 E) (θ : ℝ) :
    p.eval θ = p.constant + (Real.cos θ : ℂ) • p.cosine 0 + (Real.sin θ : ℂ) • p.sine 0 +
      ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • p.cosine 1 +
      ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • ((2 : ℂ) • p.sine 1) := by
  norm_num [eval, Fin.sum_univ_two, add_assoc, smul_smul]
  rw [Complex.cos_two_mul', Complex.sin_two_mul,
    show 2 * Complex.sin θ * Complex.cos θ = Complex.cos θ * Complex.sin θ * 2 by ring]

/-- Bilinear angular projection for the Cartesian `xy` response under a planar
rotation. The constant angular coefficient is the antisymmetric part of the
radial rank-two trace tensor, not its `xy` entry alone. -/
def rotatedTensorXY
    (tensor : Fin 2 → Fin 2 → ℂ) : TrigPolynomial 2 ℂ :=
  { constant := (tensor 0 1 - tensor 1 0) / 2
    cosine := ![0, (tensor 0 1 + tensor 1 0) / 2]
    sine := ![0, (tensor 0 0 - tensor 1 1) / 2] }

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
  simp only [rotatedTensorXY, Matrix.cons_val_zero, Matrix.cons_val_one,
    TrigPolynomial.eval_two, smul_eq_mul, mul_zero,
    add_zero]
  linear_combination -((tensor 0 1 - tensor 1 0) / 2) * htrig

end TrigPolynomial

/-- Integration over a full turn extracts the constant mode in every degree. -/
theorem TrigPolynomial.integral_eval {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (coefficients : TrigPolynomial n E) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), coefficients.eval θ) =
      (2 * Real.pi : ℝ) • coefficients.constant := by
  unfold TrigPolynomial.eval
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, sub_zero, add_eq_left,
    intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k _
    have hk : ((k.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs (m : ℕ) : Real.sin (m * (2 * Real.pi)) = 0 := by
      simpa only [sub_zero, Real.sin_zero, neg_zero] using Real.sin_nat_mul_two_pi_sub 0 m
    rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_mul_left Real.cos hk,
      intervalIntegral.integral_comp_mul_left Real.sin hk, integral_cos, integral_sin,
      mul_zero, hs, Real.cos_nat_mul_two_pi, Real.sin_zero, Real.cos_zero, sub_self,
      smul_zero, Complex.ofReal_zero, zero_smul, add_zero]
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Full angular projection inside an arbitrary weighted radial interval integral.
Only the constant harmonic survives, with no assumptions on the radial weight or
coefficients beyond those used by ordinary interval integration. -/
theorem TrigPolynomial.intervalIntegral_weighted_integral_eval {n : ℕ}
    (a b : ℝ) (weight : ℝ → ℂ)
    (coefficients : ℝ → TrigPolynomial n ℂ) :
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
  simp_rw [hneg, intervalIntegral.integral_neg] at hsub
  exact CharZero.neg_eq_self_iff.mp hsub

/-- The normalized quadratic cosine moment. -/
theorem intervalAverage_quadraticCosine (a b c : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), a + b * Real.cos θ + c * Real.cos θ ^ 2) = a + c / 2 := by
  rw [interval_average_eq_div, sub_zero]
  repeat' rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_const_mul]
  field_simp [ne_of_gt Real.pi_pos]

/-- Mean square of a Cartesian projection on the circle. -/
theorem intervalAverage_mul_cos_sq (a : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), (a * Real.cos θ) ^ 2) = a ^ 2 / 2 := by
  simpa only [mul_pow, zero_mul, zero_add] using intervalAverage_quadraticCosine 0 0 (a ^ 2)

/-- The first cosine harmonic has zero mean. -/
theorem intervalAverage_affineCosine (a b : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), a + b * Real.cos θ) = a := by
  simpa only [zero_mul, add_zero, zero_div] using intervalAverage_quadraticCosine a b 0

/-- The normalized mean of a product of two affine cosine harmonics. -/
theorem intervalAverage_mul_affineCosine (a b c d : ℝ) :
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      a * c + b * d / 2 := by
  have h : (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      fun θ => a * c + (a * d + b * c) * Real.cos θ + b * d * Real.cos θ ^ 2 := by
    funext θ
    ring
  rw [h, intervalAverage_quadraticCosine]


/-- A uniform bound controls the coefficients in the Cartesian expansion.
The factor two converts the second sine mode to its Cartesian coefficient. -/
theorem TrigPolynomial.norm_sum_le_of_eval (c : TrigPolynomial 2 ℂ)
    (M : ℝ) (h : ∀ θ, ‖c.eval θ‖ ≤ M) :
    ‖c.constant‖ + ‖c.cosine 0‖ + ‖c.sine 0‖ +
      2 * ‖c.cosine 1‖ + ‖(2 * c.sine 1)‖ ≤ 9 * M := by
  let a := c.eval 0
  let b := c.eval Real.pi
  let d := c.eval (Real.pi/2)
  let e := c.eval (-(Real.pi/2))
  have hax : a = c.constant + c.cosine 0 + c.cosine 1 := by simp [a, TrigPolynomial.eval_two]
  have hbx : b = c.constant - c.cosine 0 + c.cosine 1 := by simp [b, TrigPolynomial.eval_two, sub_eq_add_neg]
  have hdy : d = c.constant + c.sine 0 - c.cosine 1 := by simp [d, TrigPolynomial.eval_two, sub_eq_add_neg]
  have hey : e = c.constant - c.sine 0 - c.cosine 1 := by simp [e, TrigPolynomial.eval_two, sub_eq_add_neg]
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
  have hx := h2 a b (c.cosine 0) (h _) (h _) (by rw [hax,hbx]; ring)
  have hy := h2 d e (c.sine 0) (h _) (h _) (by rw [hdy,hey]; ring)
  have hc := h4 c.constant (Or.inl (by rw [hax,hbx,hdy,hey]; ring))
  have hz := h4 (c.cosine 1) (Or.inr (by rw [hax,hbx,hdy,hey]; ring))
  let t := Real.pi/4
  have hsum : (2 * c.sine 1) = c.eval t + c.eval (t+Real.pi) - 2*c.constant := by
    have hs : (((Real.sin t : ℝ) : ℂ) ^ 2) = (1/2 : ℂ) := by
      have hv : Real.sin t ^ 2 = 1/2 := by
        rw [show Real.sin t = Real.sqrt 2 / 2 from Real.sin_pi_div_four]
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [← Complex.ofReal_pow, hv]
      norm_num
    have hcs : Real.cos t = Real.sin t := by simp [t, Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp only [TrigPolynomial.eval_two, Real.sin_add_pi, Real.cos_add_pi, hcs, Complex.ofReal_neg, smul_eq_mul]
    linear_combination -(2 * (2 * c.sine 1)) * hs
  have hm : ‖(2 * c.sine 1)‖ ≤ 4*M := by
    rw [hsum]
    have hn := (norm_sub_le (c.eval t + c.eval (t+Real.pi)) (2*c.constant)).trans
      (add_le_add (norm_add_le _ _) (le_refl _))
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith [h t,h (t + Real.pi)]
  linarith


end

end AngularHarmonics
