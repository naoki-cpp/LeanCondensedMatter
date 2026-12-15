import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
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
  have hg : IntervalIntegrable (fun θ => W θ * f (φ + θ))
      volume 0 (2 * Real.pi) :=
    (hW.mul (hf.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hl : IntervalIntegrable (fun θ => W θ * f φ) volume 0 (2 * Real.pi) :=
    (hW.mul continuous_const).intervalIntegrable _ _
  unfold circleCollision circleGain AngularHarmonics.circleMean
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hg hl, intervalIntegral.integral_mul_const]
  ring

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

/-- First-harmonic transport loss rate of a differential scattering kernel
with respect to the normalized full-circle measure. For the massive Dirac
example, `W = α Δ` and the rate carries a further factor `2π ε`
(Ado et al., arXiv:1710.09354, Eq. (20)). -/
def circleTransportRate (W : ℝ → ℝ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => W θ * (1 - Real.cos θ))

/-- The transport rate is the total angular loss rate minus the first
cosine gain moment. -/
theorem circleTransportRate_eq_mean_sub_cos (W : ℝ → ℝ) (hW : Continuous W) :
    circleTransportRate W = AngularHarmonics.circleMean W -
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ) := by
  unfold circleTransportRate AngularHarmonics.circleMean
  simp_rw [mul_sub, mul_one]
  rw [intervalIntegral.integral_sub (g := fun θ => W θ * Real.cos θ)
    (hW.intervalIntegrable _ _) ((hW.mul Real.continuous_cos).intervalIntegrable _ _), sub_div]

/-- Nonnegative differential scattering weights give a nonnegative rate. -/
theorem circleTransportRate_nonneg (W : ℝ → ℝ)
    (hW : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    0 ≤ circleTransportRate W := by
  unfold circleTransportRate AngularHarmonics.circleMean
  exact div_nonneg
    (intervalIntegral.integral_nonneg (by positivity) (fun θ hθ =>
      mul_nonneg (hW θ hθ) (sub_nonneg.mpr (Real.cos_le_one θ))))
    (by positivity)

/-- The unnormalized gain action on the first harmonic has eigenvalue
equal to the first cosine moment. Only for nonzero total scattering weight
does the ratio to that weight give a normalized gain eigenvalue. -/
theorem circleGain_firstHarmonic
    (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (a b φ : ℝ) :
    circleGain W (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ) *
        (a * Real.cos φ + b * Real.sin φ) := by
  have hsin : (∫ θ in (0 : ℝ)..(2 * Real.pi), W θ * Real.sin θ) = 0 := by
    apply AngularHarmonics.integral_fullPeriod_eq_zero_of_reflection_neg
    intro θ
    simp only [hsym θ, Real.sin_two_pi_sub, mul_neg]
  let F := a * Real.cos φ + b * Real.sin φ
  let G := b * Real.cos φ - a * Real.sin φ
  have hpoint (θ : ℝ) :
      W θ * (a * Real.cos (φ + θ) + b * Real.sin (φ + θ)) =
        F * (W θ * Real.cos θ) + G * (W θ * Real.sin θ) := by
    simp only [F, G, Real.cos_add, Real.sin_add]
    ring
  unfold circleGain AngularHarmonics.circleMean
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add (f := fun θ => F * (W θ * Real.cos θ))
    (g := fun θ => G * (W θ * Real.sin θ))
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin]
  unfold F
  ring

/-- For a reflection-symmetric differential scattering kernel, every first
angular harmonic is an eigenmode of the collision operator with eigenvalue
minus the transport rate. This derives the current-relaxing factor
`1 - cos θ` rather than assuming a relaxation-time collision term. -/
theorem circleCollision_firstHarmonic (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (a b φ : ℝ) :
    circleCollision W (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      -circleTransportRate W * (a * Real.cos φ + b * Real.sin φ) := by
  rw [circleCollision_eq_gain_sub W _ hW (by fun_prop), circleGain_firstHarmonic W hW hsym,
    circleTransportRate_eq_mean_sub_cos W hW]
  ring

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
  calc
    _ = -(prefactor * circleTransportRate W * τ.lifetime) *
        (charge * field * speed * Real.cos φ) := by ring
    _ = _ := by rw [hτ]; ring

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
