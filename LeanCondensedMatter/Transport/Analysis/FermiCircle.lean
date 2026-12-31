import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanCondensedMatter.Math.Analysis.Fourier.Character
import LeanCondensedMatter.Math.Analysis.Calculus.IntervalAverage
import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Linearized Boltzmann collision on a Fermi circle

Angular scattering acts on a single isotropic shell, without any radial
density-of-states or microscopic disorder assumptions.
[Levitov, Lectures 5–7, pp. 2–3](https://www.mit.edu/~levitov/8513/lec567.pdf#page=3) uses
`dθ/(2π)` and gain minus loss; here `θ` is outgoing minus incoming, reversing his kernel argument.
See [Ado et al., Eqs. (20), (22)](https://arxiv.org/pdf/1710.09354#page=5)
for the first-harmonic relaxation rate and resulting Drude benchmark.
-/

namespace QuantumTheory.Transport

noncomputable section

open MeasureTheory
open scoped Interval

/-- Gain-minus-loss action of a scattering kernel on the Fermi circle,
written using the relative outgoing angle. Physical observables and kernels
are periodic; the formula itself is defined on real-angle representatives. -/
def circleCollision (W f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ * (f (φ + θ) - f φ))

/-- Unnormalized angular gain action of the same differential scattering
kernel as `circleCollision`. The total loss rate is the circle mean of
the kernel. -/
def circleGain (W f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ * f (φ + θ))

/-- The gain and loss terms have the same angular measure and kernel. -/
theorem circleCollision_eq_gain_sub
    (W f : ℝ → ℝ) (hW : IntervalIntegrable W volume 0 (2 * Real.pi)) (hf : Continuous f) (φ : ℝ) :
    circleCollision W f φ =
      circleGain W f φ - (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ) * f φ := by
  simp only [circleCollision, circleGain, mul_sub, mul_comm _ (f φ)]
  rw [setAverage_fun_sub (f := fun θ => W θ * f (φ + θ))
    (hW.mul_continuousOn (by fun_prop)).def' (hW.const_mul (f φ)).def', average_const_mul]

/-- At nonzero total scattering rate, the stationary shell collision equation
is equivalent to a fixed-point equation for the normalized angular gain.
This is the on-shell ladder algebra; identifying the gain with a microscopic
retarded-advanced rung requires a separate shell-limit theorem. The source
and response are arbitrary continuous angular profiles, not just first harmonics. -/
theorem circleCollision_eq_neg_source_iff_gain_fixedPoint
    (W f source : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (htotal : (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ) ≠ 0) (φ : ℝ) :
    circleCollision W f φ = -source φ ↔
      f φ = (source φ + circleGain W f φ) / (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ) := by
  rw [circleCollision_eq_gain_sub W f (hW.intervalIntegrable _ _) hf φ, eq_div_iff htotal]
  rw [mul_comm (f φ) ((⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ))]
  constructor <;> intro h <;> linarith

/-- Constants are in the kernel, including at nonzero total scattering rate. -/
theorem circleCollision_const (W : ℝ → ℝ) (c φ : ℝ) :
    circleCollision W (fun _ => c) φ = 0 := by
  simp [circleCollision]

/-- The mean of the angular collision output vanishes. This uses translation
invariance of the full-circle measure, not evenness of the kernel. -/
theorem intervalAverage_circleCollision_eq_zero
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi)) :
    (⨍ φ in (0 : ℝ)..(2 * Real.pi), circleCollision W f φ) = 0 := by
  change (⨍ φ in (0 : ℝ)..(2 * Real.pi),
    (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ * (f (φ + θ) - f φ))) = 0
  rw [intervalAverage_swap _ Real.two_pi_pos.ne Real.two_pi_pos.ne (by unfold Function.uncurry; fun_prop)]
  have hθ (θ : ℝ) : (⨍ φ in (0 : ℝ)..(2 * Real.pi), W θ * (f (φ + θ) - f φ)) = 0 := by
    rw [average_const_mul,
      hperiod.intervalAverage_translate_sub_eq_zero hf Real.two_pi_pos.ne θ, mul_zero]
  simp_rw [hθ, average_zero]

/-- The collision has a negative quadratic form. Periodicity of the profile
makes the two translated square terms cancel after averaging, so this identity
does not need reflection symmetry of the angular kernel. -/
theorem intervalAverage_mul_circleCollision_eq
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi)) :
    (⨍ φ in (0 : ℝ)..(2 * Real.pi), f φ * circleCollision W f φ) =
      -(1 / 2 : ℝ) * (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ *
        (⨍ φ in (0 : ℝ)..(2 * Real.pi), (f (φ + θ) - f φ) ^ 2)) := by
  conv_lhs => simp only [circleCollision, ← average_const_mul]
  rw [intervalAverage_swap _ Real.two_pi_pos.ne Real.two_pi_pos.ne (by unfold Function.uncurry; fun_prop)]
  have hθ (θ : ℝ) :
      (⨍ φ in (0 : ℝ)..(2 * Real.pi), f φ * (W θ * (f (φ + θ) - f φ))) =
      -(1 / 2 : ℝ) * (W θ * (⨍ φ in (0 : ℝ)..(2 * Real.pi), (f (φ + θ) - f φ) ^ 2)) := by
    have hpoint (x y : ℝ) :
        x * (W θ * (y - x)) = (W θ / 2) * ((y ^ 2 - x ^ 2) - (y - x) ^ 2) := by
      ring
    simp_rw [hpoint]
    rw [average_const_mul, setAverage_fun_sub
      (f := fun φ => f (φ + θ) ^ 2 - f φ ^ 2) (g := fun φ => (f (φ + θ) - f φ) ^ 2)
      (by apply Continuous.integrableOn_uIoc; fun_prop)
      (by apply Continuous.integrableOn_uIoc; fun_prop),
      Function.Periodic.intervalAverage_translate_sub_eq_zero (f := fun x => f x ^ 2)
        (fun x => congrArg (fun y : ℝ => y ^ 2) (hperiod x)) (by fun_prop) Real.two_pi_pos.ne θ]
    ring
  simp_rw [hθ]
  exact average_const_mul _ _ _

/-- For a nonnegative kernel, the collision cannot increase the quadratic
angular occupation functional. -/
theorem intervalAverage_mul_circleCollision_nonpos
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi))
    (hW₀ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    (⨍ φ in (0 : ℝ)..(2 * Real.pi), f φ * circleCollision W f φ) ≤ 0 := by
  rw [intervalAverage_mul_circleCollision_eq W f hW hf hperiod]
  have hmean {g : ℝ → ℝ} (_hc : Continuous g)
      (hg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ g θ) :
      0 ≤ (⨍ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
    rw [interval_average_eq_div, sub_zero]
    exact div_nonneg (intervalIntegral.integral_nonneg (by positivity) hg) (by positivity)
  have hs : Continuous (fun θ : ℝ =>
      ⨍ φ in (0 : ℝ)..(2 * Real.pi), (f (φ + θ) - f φ) ^ 2) := by
    simp only [interval_average_eq_div]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => (f (φ + θ) - f φ) ^ 2)
      (by unfold Function.uncurry; fun_prop) _ _).div_const _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (hmean (hW.mul hs) fun θ hθ => mul_nonneg (hW₀ θ hθ)
      (hmean (by fun_prop) fun _ _ => sq_nonneg _))

/-- The loss rate of an integer angular harmonic. The zero harmonic has zero
rate; the first harmonic is the transport rate. -/
def circleHarmonicRate (W : ℝ → ℝ) (n : ℤ) : ℝ :=
  (⨍ θ in (0 : ℝ)..(2 * Real.pi), W θ * (1 - Real.cos ((n : ℝ) * θ)))

/-- For an affine cosine kernel the first harmonic relaxes at the mean loss
minus half the cosine amplitude. No positivity of the kernel is needed. -/
theorem circleHarmonicRate_one_affineCosine (a b : ℝ) :
    circleHarmonicRate (fun θ => a + b * Real.cos θ) 1 = a - b / 2 := by
  simp only [circleHarmonicRate, Int.cast_one, one_mul]
  have h := AngularHarmonics.intervalAverage_mul_affineCosine a b 1 (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- The density mode is conserved, independent of the total angular loss rate. -/
@[simp] theorem circleHarmonicRate_zero (W : ℝ → ℝ) :
    circleHarmonicRate W 0 = 0 := by
  simp [circleHarmonicRate]

/-- A nonnegative differential scattering kernel has nonnegative harmonic
loss rates. This uses no reflection assumption. -/
theorem circleHarmonicRate_nonneg (W : ℝ → ℝ) (n : ℤ)
    (hi : IntervalIntegrable W volume 0 (2 * Real.pi))
    (hW : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    0 ≤ circleHarmonicRate W n := by
  have _hi : IntervalIntegrable (fun θ => W θ * (1 - Real.cos ((n : ℝ) * θ)))
      volume 0 (2 * Real.pi) := hi.mul_continuousOn (by fun_prop)
  rw [circleHarmonicRate, interval_average_eq_div, sub_zero]
  exact div_nonneg
    (intervalIntegral.integral_nonneg (by positivity) (fun θ hθ =>
      mul_nonneg (hW θ hθ) (sub_nonneg.mpr (Real.cos_le_one _))))
    (by positivity)

/-- On each real projection of a character, the collision operator acts by the
complex gain-minus-loss multiplier. The positive angular shift selects index `-n`. -/
theorem circleCollision_fourier (W : ℝ → ℝ) (hW : IntervalIntegrable W volume 0 (2 * Real.pi))
    (n : ℤ) (L : ℂ →L[ℝ] ℝ) (φ : ℝ) :
    circleCollision W (fun θ => L (fourier n (θ : AddCircle (2 * Real.pi)))) φ =
      L ((fourierCoeffOn Real.two_pi_pos (fun θ => (W θ : ℂ)) (-n) -
        fourierCoeffOn Real.two_pi_pos (fun θ => (W θ : ℂ)) 0) *
          fourier n (φ : AddCircle (2 * Real.pi))) := by
  rw [circleCollision_eq_gain_sub W _ hW (by simp only [AngularHarmonics.fourier_two_pi_apply]; fun_prop),
    circleGain,
    AngularHarmonics.intervalAverage_mul_fourier_translate W hW, sub_mul, map_sub,
    ← AngularHarmonics.intervalAverage_eq_fourierCoeffOn_zero W hW, ← Complex.real_smul,
    map_smul, smul_eq_mul]

/-- The relaxation rate is the real part of the loss-minus-gain multiplier.
The kernel is sampled on one turn and need not be reflection symmetric. -/
theorem circleHarmonicRate_eq_fourierCoeffOn (W : ℝ → ℝ) (hW : IntervalIntegrable W volume 0 (2 * Real.pi)) (n : ℤ) :
    circleHarmonicRate W n =
      (fourierCoeffOn Real.two_pi_pos (fun θ => (W θ : ℂ)) 0 -
        fourierCoeffOn Real.two_pi_pos (fun θ => (W θ : ℂ)) (-n)).re := by
  have _hi : IntervalIntegrable (fun θ => W θ * (Real.cos ((n : ℝ) * θ) - 1))
      volume 0 (2 * Real.pi) := hW.mul_continuousOn (by fun_prop)
  have _hn : IntervalIntegrable (fun θ => -(W θ * (Real.cos ((n : ℝ) * θ) - 1)))
      volume 0 (2 * Real.pi) := _hi.neg
  rw [← neg_sub, Complex.neg_re]
  have h := circleCollision_fourier W hW n Complex.reCLM 0
  simp only [circleCollision, zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one,
    AngularHarmonics.fourier_two_pi_apply, Complex.reCLM_apply, Complex.one_re] at h
  rw [← h]
  simp only [circleHarmonicRate, interval_average_eq_div, sub_zero, Complex.exp_ofReal_mul_I_re,
    show ∀ x : ℝ, 1 - x = -(x - 1) from fun x => (neg_sub x 1).symm,
    mul_neg, intervalIntegral.integral_neg, neg_div]

/-- A reflection-symmetric collision kernel diagonalizes in integer angular
harmonics. Both real sine and cosine components have eigenvalue minus the
same loss rate. Without reflection symmetry the sine gain moment need not vanish. -/
theorem circleCollision_harmonic (W : ℝ → ℝ) (hW : IntervalIntegrable W volume 0 (2 * Real.pi))
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (n : ℤ) (a b φ : ℝ) :
    circleCollision W (fun θ => a * Real.cos ((n : ℝ) * θ) + b * Real.sin ((n : ℝ) * θ)) φ =
      -circleHarmonicRate W n * (a * Real.cos ((n : ℝ) * φ) + b * Real.sin ((n : ℝ) * φ)) := by
  let K := fun θ => (W θ : ℂ)
  have him : (fourierCoeffOn Real.two_pi_pos K (-n) - fourierCoeffOn Real.two_pi_pos K 0).im = 0 := by
    have _hi : IntervalIntegrable (fun θ => W θ * Real.sin ((n : ℝ) * θ))
        volume 0 (2 * Real.pi) := hW.mul_continuousOn (by fun_prop)
    have h := circleCollision_fourier W hW n Complex.imCLM 0
    simp only [circleCollision, zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one,
      AngularHarmonics.fourier_two_pi_apply, Complex.imCLM_apply, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_im] at h
    rw [← h, interval_average_eq_div, sub_zero,
      AngularHarmonics.integral_fullPeriod_eq_zero_of_reflection_neg _ _hi, zero_div]
    intro θ
    simp only [hsym θ, mul_sub, Real.sin_int_mul_two_pi_sub, mul_neg]
  have hmul : fourierCoeffOn Real.two_pi_pos K (-n) - fourierCoeffOn Real.two_pi_pos K 0 =
      ↑(-circleHarmonicRate W n) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, circleHarmonicRate_eq_fourierCoeffOn W hW, ← Complex.neg_re, neg_sub]
    · exact him
  have h := circleCollision_fourier W hW n (a • Complex.reCLM + b • Complex.imCLM) φ
  rw [hmul, ← Complex.real_smul, map_smul, smul_eq_mul] at h
  simpa only [add_apply, smul_apply, smul_eq_mul,
    AngularHarmonics.fourier_two_pi_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h

/-- The driven stationary linearized Boltzmann equation on the first
angular harmonic of an isotropic Fermi circle. The physical collision
normalization is `prefactor`; the positive lifetime is identified by the
inverse collision eigenvalue, not inserted as a relaxation-time ansatz.

Here the response is the coefficient of the perturbation after extracting
the zero-temperature energy-shell occupation derivative. -/
theorem circleCollision_stationary_electricField
    (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ)
    (prefactor charge field speed : ℝ) (τ : PositiveTransportLifetime)
    (hτ : prefactor * circleHarmonicRate W 1 * τ.lifetime = 1) (φ : ℝ) :
    prefactor * circleCollision W
        (fun θ => (charge * field * speed * τ.lifetime) * Real.cos θ) φ =
      -(charge * field * speed * Real.cos φ) := by
  have h := circleCollision_harmonic W (hW.intervalIntegrable _ _) hsym 1
    (charge * field * speed * τ.lifetime) 0 φ
  simp only [Int.cast_one, one_mul, zero_mul, add_zero] at h
  rw [h]
  linear_combination -(charge * field * speed * Real.cos φ) * hτ

/-- The longitudinal current of the stationary first-harmonic response is
the applied electric field times the existing Fermi-surface conductivity.
The normalized angular mean supplies the factor `speed² / 2`. This is
a shell kinetic calculation, not a microscopic Kubo limit. -/
theorem circle_electricField_current_eq
    (charge field densityOfStates speed : ℝ) (τ : PositiveTransportLifetime) :
    charge * densityOfStates * (⨍ θ in (0 : ℝ)..(2 * Real.pi), (speed * Real.cos θ) *
        ((charge * field * speed * τ.lifetime) * Real.cos θ)) =
      field * fermiSurfaceRelaxationTimeConductivity charge densityOfStates
        (speed ^ 2 / 2) τ := by
  have h := AngularHarmonics.intervalAverage_mul_affineCosine
    0 speed 0 (charge * field * speed * τ.lifetime)
  simp only [zero_add, zero_mul] at h
  rw [h]
  unfold fermiSurfaceRelaxationTimeConductivity
  ring

end

end QuantumTheory.Transport
