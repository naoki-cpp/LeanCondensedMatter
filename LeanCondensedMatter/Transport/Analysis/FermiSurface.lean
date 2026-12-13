import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial state count and density of states

An isotropic momentum ball in dimension d has state count C p^d for a supplied
normalization C (the unit-ball volume times the momentum-measure prefactor).
On a regular increasing dispersion branch the energy derivative is the
corresponding radial density-of-states factor C d p^(d-1)/|dE/dp|.
The two-dimensional physical-momentum convention is a specialization.

The geometric state-count formula and the inverse-branch derivative are supplied
inputs; this module does not establish the volume of a general Euclidean ball,
a global inverse, a coarea theorem, or a count for disconnected occupied regions.
-/

namespace QuantumTheory.Transport

noncomputable section

/-- State count for a radial ball with supplied normalized unit-ball volume. -/
def radialStateCount (d : ℕ) (coefficient radius : ℝ) : ℝ :=
  coefficient * radius ^ d

/-- Density-of-states factor of a single regular radial shell.
Physical use assumes a positive dimension and radius and nonzero slope. -/
def radialDensityOfStates (d : ℕ) (coefficient radius slope : ℝ) : ℝ :=
  coefficient * ((d : ℝ) * radius ^ (d - 1) / |slope|)

/-- The radial DOS is positive for positive geometric factors and nonzero slope. -/
theorem radialDensityOfStates_pos (d : ℕ) (coefficient radius slope : ℝ)
    (hd : 0 < d) (hcoefficient : 0 < coefficient)
    (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates d coefficient radius slope :=
  mul_pos hcoefficient
    (div_pos (mul_pos (Nat.cast_pos.mpr hd) (pow_pos hradius _))
      (abs_pos.mpr hslope))

/-- On an increasing inverse branch the DOS is the energy derivative of the
normalized radial state count, in arbitrary natural dimension. -/
theorem hasDerivAt_radialStateCount_of_inverseSlope
    (d : ℕ) (coefficient μ slope : ℝ) (radius : ℝ → ℝ) (hslope : 0 < slope)
    (hradius : HasDerivAt radius slope⁻¹ μ) :
    HasDerivAt (fun E => radialStateCount d coefficient (radius E))
      (radialDensityOfStates d coefficient (radius μ) slope) μ := by
  have h : HasDerivAt (fun E => coefficient * radius E ^ d)
      (coefficient * ((d : ℝ) * radius μ ^ (d - 1) * slope⁻¹)) μ :=
    (hradius.pow d).const_mul coefficient
  have heq : coefficient * ((d : ℝ) * radius μ ^ (d - 1) * slope⁻¹) =
      radialDensityOfStates d coefficient (radius μ) slope := by
    rw [radialDensityOfStates, abs_of_pos hslope, div_eq_mul_inv]
  rw [heq] at h
  exact h

/-! ## Two-dimensional physical momentum -/

/-- State count per unit area inside a momentum disk, for one continuum band. -/
def radialStateCount2D (hbar radius : ℝ) : ℝ :=
  radialStateCount 2 (momentumMeasurePrefactor hbar * Real.pi) radius

/-- Single regular Fermi-circle DOS in the two-dimensional continuum convention. -/
def radialDensityOfStates2D (hbar radius slope : ℝ) : ℝ :=
  radialDensityOfStates 2 (momentumMeasurePrefactor hbar * Real.pi) radius slope

/-- Explicit Fermi-circle Jacobian in the physical-momentum convention. -/
theorem radialDensityOfStates2D_eq (hbar radius slope : ℝ) :
    radialDensityOfStates2D hbar radius slope =
      momentumMeasurePrefactor hbar * (2 * Real.pi * radius / |slope|) := by
  norm_num [radialDensityOfStates2D, radialDensityOfStates, div_eq_mul_inv]
  ring

/-- A regular Fermi circle has positive density-of-states factor. -/
theorem radialDensityOfStates2D_pos (hbar radius slope : ℝ)
    (hhbar : hbar ≠ 0) (hradius : 0 < radius) (hslope : slope ≠ 0) :
    0 < radialDensityOfStates2D hbar radius slope :=
  radialDensityOfStates_pos 2 _ radius slope (by norm_num)
    (mul_pos (momentumMeasurePrefactor_pos hbar hhbar) Real.pi_pos) hradius hslope

/-! ## Isotropic Fermi-circle collision -/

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
with respect to the normalized full-circle measure. -/
def circleTransportRate (W : ℝ → ℝ) : ℝ :=
  AngularHarmonics.circleMean (fun θ => W θ * (1 - Real.cos θ))

/-- The transport rate is the total angular loss rate minus the first
cosine gain moment. -/
theorem circleTransportRate_eq_mean_sub_cos (W : ℝ → ℝ) (hW : Continuous W) :
    circleTransportRate W = AngularHarmonics.circleMean W -
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ) := by
  unfold circleTransportRate AngularHarmonics.circleMean
  simp_rw [mul_sub, mul_one]
  have h₁ : IntervalIntegrable W volume 0 (2 * Real.pi) :=
    hW.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun θ => W θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (hW.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂]
  ring

/-- Nonnegative differential scattering weights give a nonnegative rate. -/
theorem circleTransportRate_nonneg (W : ℝ → ℝ)
    (hW : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ W θ) :
    0 ≤ circleTransportRate W := by
  unfold circleTransportRate AngularHarmonics.circleMean
  exact div_nonneg
    (intervalIntegral.integral_nonneg (by positivity) (fun θ hθ =>
      mul_nonneg (hW θ hθ) (sub_nonneg.mpr (Real.cos_le_one θ))))
    (by positivity)

/-- For a reflection-symmetric differential scattering kernel, every first
angular harmonic is an eigenmode of the collision operator with eigenvalue
minus the transport rate. This derives the current-relaxing factor
`1 - cos θ` rather than assuming a relaxation-time collision term. -/
theorem circleCollision_firstHarmonic (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (a b φ : ℝ) :
    circleCollision W (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      -circleTransportRate W * (a * Real.cos φ + b * Real.sin φ) := by
  have hsin : (∫ θ in (0 : ℝ)..(2 * Real.pi), W θ * Real.sin θ) = 0 := by
    apply AngularHarmonics.integral_fullPeriod_eq_zero_of_reflection_neg
    intro θ
    change W (2 * Real.pi - θ) * Real.sin (2 * Real.pi - θ) =
      -(W θ * Real.sin θ)
    rw [hsym θ, Real.sin_two_pi_sub, mul_neg]
  let F : ℝ := a * Real.cos φ + b * Real.sin φ
  let G : ℝ := b * Real.cos φ - a * Real.sin φ
  have hpoint (θ : ℝ) :
      W θ * ((a * Real.cos (φ + θ) + b * Real.sin (φ + θ)) - F) =
        (-F) * (W θ * (1 - Real.cos θ)) + G * (W θ * Real.sin θ) := by
    dsimp only [F, G]
    rw [Real.cos_add, Real.sin_add]
    ring
  have h1 : IntervalIntegrable (fun θ => (-F) * (W θ * (1 - Real.cos θ)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hW.mul (continuous_const.sub Real.continuous_cos))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => G * (W θ * Real.sin θ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hW.mul Real.continuous_sin)).intervalIntegrable _ _
  change AngularHarmonics.circleMean
      (fun θ => W θ * ((a * Real.cos (φ + θ) + b * Real.sin (φ + θ)) - F)) =
    -circleTransportRate W * F
  unfold circleTransportRate AngularHarmonics.circleMean
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsin]
  ring

/-- The unnormalized gain action on the first harmonic has eigenvalue
equal to the first cosine moment. Dividing by the total scattering weight
gives the normalized ladder eigenvalue. -/
theorem circleGain_firstHarmonic
    (W : ℝ → ℝ) (hW : Continuous W)
    (hsym : ∀ θ, W (2 * Real.pi - θ) = W θ) (a b φ : ℝ) :
    circleGain W (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ) *
        (a * Real.cos φ + b * Real.sin φ) := by
  have hf : Continuous (fun θ : ℝ => a * Real.cos θ + b * Real.sin θ) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have h := circleCollision_firstHarmonic W hW hsym a b φ
  rw [circleCollision_eq_gain_sub _ _ hW hf,
    circleTransportRate_eq_mean_sub_cos W hW] at h
  calc
    _ = -(AngularHarmonics.circleMean W -
          AngularHarmonics.circleMean (fun θ => W θ * Real.cos θ)) *
          (a * Real.cos φ + b * Real.sin φ) +
        AngularHarmonics.circleMean W * (a * Real.cos φ + b * Real.sin φ) := by
          linarith only [h]
    _ = _ := by ring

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
