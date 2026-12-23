import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Linearized Boltzmann collision on a Fermi circle

Angular scattering acts on a single isotropic shell, without any radial
density-of-states or microscopic disorder assumptions. See
[Ado et al., Eqs. (20), (22)](https://arxiv.org/pdf/1710.09354#page=5)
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
  AngularHarmonics.circleMean (fun θ => W θ * (f (φ + θ) - f φ))

/-- Unnormalized angular gain action of the same differential scattering
kernel as `circleCollision`. The total loss rate is the circle mean of
the kernel. -/
def circleGain (W f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => W θ * f (φ + θ))

/-- The gain and loss terms have the same angular measure and kernel. -/
theorem circleCollision_eq_gain_sub
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f) (φ : ℝ) :
    circleCollision W f φ =
      circleGain W f φ - AngularHarmonics.circleMean W * f φ := by
  simpa only [circleCollision, circleGain, sub_eq_add_neg, mul_add, mul_neg, one_mul, neg_mul,
    mul_comm (f φ)] using AngularHarmonics.circleMean_linearCombination 1 (-f φ)
      (f := fun θ => W θ * f (φ + θ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hW.intervalIntegrable _ _)

/-- At nonzero total scattering rate, the stationary shell collision equation
is equivalent to a fixed-point equation for the normalized angular gain.
This is the on-shell ladder algebra; identifying the gain with a microscopic
retarded-advanced rung requires a separate shell-limit theorem. The source
and response are arbitrary continuous angular profiles, not just first harmonics. -/
theorem circleCollision_eq_neg_source_iff_gain_fixedPoint
    (W f source : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (htotal : AngularHarmonics.circleMean W ≠ 0) (φ : ℝ) :
    circleCollision W f φ = -source φ ↔
      f φ = (source φ + circleGain W f φ) / AngularHarmonics.circleMean W := by
  rw [circleCollision_eq_gain_sub W f hW hf φ, eq_div_iff htotal]
  rw [mul_comm (f φ) (AngularHarmonics.circleMean W)]
  constructor <;> intro h <;> linarith

private theorem circleMean_translate {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    AngularHarmonics.circleMean (fun φ => f (φ + a)) =
      AngularHarmonics.circleMean f := by
  unfold AngularHarmonics.circleMean
  rw [intervalIntegral.integral_comp_add_right]
  congr 1
  rw [zero_add, add_comm (2 * Real.pi) a]
  simpa only [zero_add] using hf.intervalIntegral_add_eq a 0

private theorem circleMean_swap (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    AngularHarmonics.circleMean (fun x => AngularHarmonics.circleMean (F x)) =
      AngularHarmonics.circleMean (fun y => AngularHarmonics.circleMean (fun x => F x y)) := by
  unfold AngularHarmonics.circleMean
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have h₀ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h := hF.continuousOn.integrableOn_compact
    (μ := volume) (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)))
  have hs : Set.uIoc 0 (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) := by
    rw [Set.uIoc_of_le h₀]
    exact Set.Ioc_subset_Icc_self
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi)
    (h.mono_set (Set.prod_mono hs hs))]

private theorem circleMean_const_mul (a : ℝ) (f : ℝ → ℝ) :
    AngularHarmonics.circleMean (fun x => a * f x) = a * AngularHarmonics.circleMean f := by
  unfold AngularHarmonics.circleMean
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Constants are in the kernel, including at nonzero total scattering rate. -/
theorem circleCollision_const (W : ℝ → ℝ) (c φ : ℝ) :
    circleCollision W (fun _ => c) φ = 0 := by
  simp [circleCollision, AngularHarmonics.circleMean]

/-- The mean of the angular collision output vanishes. This uses translation
invariance of the full-circle measure, not evenness of the kernel. -/
theorem circleMean_circleCollision_eq_zero
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi)) :
    AngularHarmonics.circleMean (circleCollision W f) = 0 := by
  change AngularHarmonics.circleMean (fun φ =>
    AngularHarmonics.circleMean (fun θ => W θ * (f (φ + θ) - f φ))) = 0
  rw [circleMean_swap _ (by unfold Function.uncurry; fun_prop)]
  have hθ (θ : ℝ) : AngularHarmonics.circleMean (fun φ => W θ * (f (φ + θ) - f φ)) = 0 := by
    rw [circleMean_const_mul]
    have h := AngularHarmonics.circleMean_linearCombination 1 (-1)
      ((by fun_prop : Continuous (fun φ => f (φ + θ))).intervalIntegrable 0 (2 * Real.pi))
      (hf.intervalIntegrable 0 (2 * Real.pi))
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, circleMean_translate hperiod θ, sub_self] at h
    rw [h, mul_zero]
  simp_rw [hθ]
  simp only [AngularHarmonics.circleMean, intervalIntegral.integral_zero, zero_div]

/-- The collision has a negative quadratic form. Periodicity of the profile
makes the two translated square terms cancel after averaging, so this identity
does not need reflection symmetry of the angular kernel. -/
theorem circleMean_mul_circleCollision_eq
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi)) :
    AngularHarmonics.circleMean (fun φ => f φ * circleCollision W f φ) =
      -(1 / 2 : ℝ) * AngularHarmonics.circleMean (fun θ => W θ *
        AngularHarmonics.circleMean (fun φ => (f (φ + θ) - f φ) ^ 2)) := by
  conv_lhs => simp only [circleCollision, ← circleMean_const_mul]
  rw [circleMean_swap _ (by unfold Function.uncurry; fun_prop)]
  have hθ (θ : ℝ) :
      AngularHarmonics.circleMean (fun φ => f φ * (W θ * (f (φ + θ) - f φ))) =
      -(1 / 2 : ℝ) * (W θ * AngularHarmonics.circleMean (fun φ => (f (φ + θ) - f φ) ^ 2)) := by
    let f₂ := fun φ => f φ ^ 2
    let g := fun φ => f₂ (φ + θ) - f₂ φ
    let s := fun φ => (f (φ + θ) - f φ) ^ 2
    have hf₂ : Continuous f₂ := by dsimp [f₂]; fun_prop
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hs : Continuous s := by dsimp [s]; fun_prop
    have hperiod₂ : Function.Periodic f₂ (2 * Real.pi) := fun φ =>
      congrArg (fun x : ℝ => x ^ 2) (hperiod φ)
    have hgmean : AngularHarmonics.circleMean g = 0 := by
      have h := AngularHarmonics.circleMean_linearCombination 1 (-1)
        ((by fun_prop : Continuous (fun φ => f₂ (φ + θ))).intervalIntegrable 0 (2 * Real.pi))
        (hf₂.intervalIntegrable 0 (2 * Real.pi))
      simpa only [g, one_mul, neg_one_mul, ← sub_eq_add_neg, circleMean_translate hperiod₂ θ,
        sub_self] using h
    have hpoint (φ : ℝ) :
        f φ * (W θ * (f (φ + θ) - f φ)) = (W θ / 2) * g φ + (-(W θ / 2)) * s φ := by
      dsimp [f₂, g, s]
      ring
    simp_rw [hpoint]
    rw [AngularHarmonics.circleMean_linearCombination _ _
      (hg.intervalIntegrable _ _) (hs.intervalIntegrable _ _), hgmean]
    ring
  simp_rw [hθ]
  exact circleMean_const_mul _ _

/-- For a nonnegative kernel, the collision cannot increase the quadratic
angular occupation functional. -/
theorem circleMean_mul_circleCollision_nonpos
    (W f : ℝ → ℝ) (hW : Continuous W) (hf : Continuous f)
    (hperiod : Function.Periodic f (2 * Real.pi))
    (hW₀ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    AngularHarmonics.circleMean (fun φ => f φ * circleCollision W f φ) ≤ 0 := by
  rw [circleMean_mul_circleCollision_eq W f hW hf hperiod]
  have hmean {g : ℝ → ℝ} (hg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ g θ) :
      0 ≤ AngularHarmonics.circleMean g :=
    div_nonneg (intervalIntegral.integral_nonneg (by positivity) hg) (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (hmean fun θ hθ => mul_nonneg (hW₀ θ hθ) (hmean fun _ _ => sq_nonneg _))

/-- The loss rate of an integer angular harmonic. The zero harmonic has zero
rate; the first harmonic is the transport rate. -/
def circleHarmonicRate (W : ℝ → ℝ) (n : ℤ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => W θ * (1 - Real.cos ((n : ℝ) * θ)))

/-- The density mode is conserved, independent of the total angular loss rate. -/
@[simp] theorem circleHarmonicRate_zero (W : ℝ → ℝ) :
    circleHarmonicRate W 0 = 0 := by
  simp [circleHarmonicRate, AngularHarmonics.circleMean]

/-- First-harmonic transport loss rate of a differential scattering kernel
with respect to the normalized full-circle measure. For the massive Dirac
example, `W = α Δ` and the rate carries a further factor `2π ε`
(Ado et al., arXiv:1710.09354, Eq. (20)). -/
def circleTransportRate (W : ℝ → ℝ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => W θ * (1 - Real.cos θ))

/-- The general harmonic rate recovers the existing transport rate. -/
@[simp] theorem circleHarmonicRate_one (W : ℝ → ℝ) :
    circleHarmonicRate W 1 = circleTransportRate W := by
  simp only [circleHarmonicRate, circleTransportRate, Int.cast_one, one_mul]

private theorem circleHarmonicRate_eq_mean_sub_cos
    (W : ℝ → ℝ) (hW : Continuous W) (n : ℤ) :
    circleHarmonicRate W n = AngularHarmonics.circleMean W -
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos ((n : ℝ) * θ)) := by
  simpa only [circleHarmonicRate, sub_eq_add_neg, mul_add, mul_one, mul_neg, one_mul, neg_one_mul] using
    AngularHarmonics.circleMean_linearCombination 1 (-1)
      (g := fun θ => W θ * Real.cos ((n : ℝ) * θ))
      (hW.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)

/-- The transport rate is the total angular loss rate minus the first
cosine gain moment. -/
theorem circleTransportRate_eq_mean_sub_cos (W : ℝ → ℝ) (hW : Continuous W) :
    circleTransportRate W = AngularHarmonics.circleMean W -
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ) := by
  simpa only [circleHarmonicRate_one, Int.cast_one, one_mul] using
    circleHarmonicRate_eq_mean_sub_cos W hW 1

/-- A nonnegative differential scattering kernel has nonnegative harmonic
loss rates. This uses no reflection assumption. -/
theorem circleHarmonicRate_nonneg (W : ℝ → ℝ) (n : ℤ)
    (hW : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    0 ≤ circleHarmonicRate W n := by
  unfold circleHarmonicRate AngularHarmonics.circleMean
  exact div_nonneg
    (intervalIntegral.integral_nonneg (by positivity) (fun θ hθ =>
      mul_nonneg (hW θ hθ) (sub_nonneg.mpr (Real.cos_le_one _))))
    (by positivity)

/-- Nonnegative differential scattering weights give a nonnegative rate. -/
theorem circleTransportRate_nonneg (W : ℝ → ℝ)
    (hW : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    0 ≤ circleTransportRate W :=
  by simpa only [circleHarmonicRate_one] using circleHarmonicRate_nonneg W 1 hW

/-- A reflection-symmetric collision kernel diagonalizes in integer angular
harmonics. Both real sine and cosine components have eigenvalue minus the
same loss rate. Without reflection symmetry the sine gain moment need not vanish. -/
theorem circleCollision_harmonic (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (n : ℤ) (a b φ : ℝ) :
    circleCollision W (fun θ => a * Real.cos ((n : ℝ) * θ) + b * Real.sin ((n : ℝ) * θ)) φ =
      -circleHarmonicRate W n * (a * Real.cos ((n : ℝ) * φ) + b * Real.sin ((n : ℝ) * φ)) := by
  have hsin : AngularHarmonics.circleMean (fun θ => W θ * Real.sin ((n : ℝ) * θ)) = 0 := by
    unfold AngularHarmonics.circleMean
    rw [AngularHarmonics.integral_fullPeriod_eq_zero_of_reflection_neg, zero_div]
    intro θ
    simp only [hsym θ, mul_sub, Real.sin_int_mul_two_pi_sub, mul_neg]
  let F := a * Real.cos ((n : ℝ) * φ) + b * Real.sin ((n : ℝ) * φ)
  let G := b * Real.cos ((n : ℝ) * φ) - a * Real.sin ((n : ℝ) * φ)
  have hpoint (θ : ℝ) :
      W θ * (a * Real.cos ((n : ℝ) * (φ + θ)) + b * Real.sin ((n : ℝ) * (φ + θ))) =
        F * (W θ * Real.cos ((n : ℝ) * θ)) + G * (W θ * Real.sin ((n : ℝ) * θ)) := by
    simp only [F, G, mul_add, Real.cos_add, Real.sin_add]
    ring
  rw [circleCollision_eq_gain_sub W _ hW (by fun_prop), circleHarmonicRate_eq_mean_sub_cos W hW]
  simp only [circleGain, hpoint]
  rw [AngularHarmonics.circleMean_linearCombination F G
    (f := fun θ => W θ * Real.cos ((n : ℝ) * θ)) (g := fun θ => W θ * Real.sin ((n : ℝ) * θ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), hsin]
  unfold F
  ring

/-- For a reflection-symmetric differential scattering kernel, every first
angular harmonic is an eigenmode with eigenvalue minus the transport rate. -/
theorem circleCollision_firstHarmonic (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (a b φ : ℝ) :
    circleCollision W (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      -circleTransportRate W * (a * Real.cos φ + b * Real.sin φ) := by
  simpa only [circleHarmonicRate_one, Int.cast_one, one_mul] using
    circleCollision_harmonic W hW hsym 1 a b φ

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
    (hτ : prefactor * circleTransportRate W * τ.lifetime = 1) (φ : ℝ) :
    prefactor * circleCollision W
        (fun θ => (charge * field * speed * τ.lifetime) * Real.cos θ) φ =
      -(charge * field * speed * Real.cos φ) := by
  have h := circleCollision_firstHarmonic W hW hsym
    (charge * field * speed * τ.lifetime) 0 φ
  simp only [zero_mul, add_zero] at h
  rw [h]
  linear_combination -(charge * field * speed * Real.cos φ) * hτ

/-- The longitudinal current of the stationary first-harmonic response is
the applied electric field times the existing Fermi-surface conductivity.
The normalized angular mean supplies the factor `speed² / 2`. This is
a shell kinetic calculation, not a microscopic Kubo limit. -/
theorem circle_electricField_current_eq
    (charge field densityOfStates speed : ℝ) (τ : PositiveTransportLifetime) :
    charge * densityOfStates * AngularHarmonics.circleMean
      (fun θ => (speed * Real.cos θ) *
        ((charge * field * speed * τ.lifetime) * Real.cos θ)) =
      field * fermiSurfaceRelaxationTimeConductivity charge densityOfStates
        (speed ^ 2 / 2) τ := by
  have h := AngularHarmonics.circleMean_mul_affineCosine
    0 speed 0 (charge * field * speed * τ.lifetime)
  simp only [zero_add, zero_mul] at h
  rw [h]
  unfold fermiSurfaceRelaxationTimeConductivity
  ring

end

end QuantumTheory.Transport
