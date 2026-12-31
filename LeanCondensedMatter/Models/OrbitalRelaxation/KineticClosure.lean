import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import LeanCondensedMatter.Math.Geometry.AngularKernel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Conditional orbital relaxation from a stationary quadrupole mode

This finite-mode kinetic benchmark combines the exact orbital double-commutator
coefficient with the degree-two eigenmode of a supplied angular collision
kernel. It explicitly assumes a quasistationary quadrupole balance and a
polarization-to-quadrupole dynamical coupling; these assumptions constitute a
second-order kinetic closure, not consequences of the matrix Hamiltonian.

The resulting exponential law follows from the scalar decay equation in
`Analysis.ODE` and applies to the specified finite-mode closure.
It does not derive the collision moments from a continuous kernel or establish
a controlled microscopic approximation. The continuous spherical average of the
quartic double commutator is a separate result in `OrbitalRelaxation.SphereMoments`.

Physical motivation: Sohn, Lee, and Lee, Phys. Rev. Lett. 132, 246301 (2024),
supplemental Sec. I.A.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel

variable {Ω : Type*} [Fintype Ω]

/-- A finite, quasistationary degree-two kinetic closure for one orbital
polarization component. The quadrupole is assumed to occupy the specified
traceless mode, whose collision eigenvalue is supplied by `AngularKernelMoments`.

The stationary balance and polarization equation are physical closure
assumptions. The collision eigenmode identity and quartic matrix coefficient
are independently verified, but their microscopic coupling is not derived. -/
structure QuasistationaryOrbitalKineticClosure
    (data : AngularKernelMoments Ω) (axis i j : Fin 3)
    (ℏ c₁ c₂ r : ℝ) where
  /-- Observable orbital polarization of the selected Cartesian component. -/
  polarization : ℝ → ℝ
  /-- Amplitude of the selected traceless degree-two angular mode. -/
  quadrupoleAmplitude : ℝ → ℝ
  /-- Strictly positive second-harmonic collision rate. -/
  degreeTwoRate_pos : 0 < data.degreeTwoRate
  /-- Positive Planck constant for the physical interpretation. -/
  hbar_pos : 0 < ℏ
  /-- The selected angular quadrupole is observable on the finite grid. -/
  mode_nonzero : ∃ p, quadrupoleMode data.direction i j p ≠ 0
  /-- Quasistationary balance between collision loss and polarization source. -/
  stationary_quadrupole : ∀ t p,
    finiteCollision data.kernel
        (quadrupoleAmplitude t • quadrupoleMode data.direction i j) p =
      -(polarization t) * quadrupoleMode data.direction i j p
  /-- Phenomenological orbital-to-quadrupole coupling, with the *proved*
  matrix coefficient and finite quartic cubature. This is not a microscopic
  kinetic equation derived from the Hamiltonian. -/
  polarization_dynamics : ∀ t,
    HasDerivAt polarization
      (-(orbitalRate axis ℏ 1 c₁ c₂ r (_hbar_ne := ⟨hbar_pos.ne'⟩) *
          quadrupoleAmplitude t)) t

namespace QuasistationaryOrbitalKineticClosure

variable {data : AngularKernelMoments Ω} {axis i j : Fin 3}
variable {ℏ c₁ c₂ r : ℝ}
variable (closure : QuasistationaryOrbitalKineticClosure data axis i j ℏ c₁ c₂ r)

/-- The collision eigenvalue `-I₂` determines the stationary quadrupole response.
The mode time `τ₂ = I₂⁻¹` is not the orbital polarization decay time `τₒ`. -/
theorem quadrupoleAmplitude_eq (t : ℝ) :
    closure.quadrupoleAmplitude t =
      data.degreeTwoRate⁻¹ * closure.polarization t := by
  obtain ⟨p, hp⟩ := closure.mode_nonzero
  have hs := closure.stationary_quadrupole t p
  rw [map_smul, Pi.smul_apply, smul_eq_mul, data.collision_quadrupole] at hs
  have heq : closure.quadrupoleAmplitude t * data.degreeTwoRate =
      closure.polarization t := by
    apply mul_right_cancel₀ hp
    nlinarith [hs]
  rw [inv_mul_eq_div]
  exact (eq_div_iff closure.degreeTwoRate_pos.ne').mpr heq

/-- The orbital polarization obeys a decay equation with a coefficient
identified from the finite double commutator and the degree-two collision
eigenvalue. The dynamical coupling is supplied by the named closure. -/
theorem hasDerivAt_polarization (t : ℝ) :
    have _hr : data.degreeTwoRate ≠ 0 := closure.degreeTwoRate_pos.ne'
    HasDerivAt closure.polarization
      (-(orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r
          (_hbar_ne := ⟨closure.hbar_pos.ne'⟩) * closure.polarization t)) t := by
  intro hr
  have _hℏ : ℏ ≠ 0 := closure.hbar_pos.ne'
  convert closure.polarization_dynamics t using 1
  simp only [closure.quadrupoleAmplitude_eq t, orbitalRate]
  ring

/-- The finite quasistationary closure has a unique global polarization
trajectory determined by its value at time zero. This statement is conditional
on the closure holding at every real time, not an unconditional material law. -/
theorem polarization_eq_exp (t : ℝ) :
    have _hr : data.degreeTwoRate ≠ 0 := closure.degreeTwoRate_pos.ne'
    closure.polarization t =
      closure.polarization 0 *
        Real.exp (-(orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r
          (_hbar_ne := ⟨closure.hbar_pos.ne'⟩) * t)) := by
  intro hr
  letI : NeZero ℏ := ⟨closure.hbar_pos.ne'⟩
  let rate := orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r
  simpa only [smul_eq_mul, mul_neg, ← Real.exp_eq_exp_ℝ, mul_comm] using
    NormedSpace.eq_exp_smul_initial_of_hasDerivAt (-rate) closure.polarization
      (fun s => by simpa only [smul_eq_mul, neg_mul] using closure.hasDerivAt_polarization s) t

include closure in
/-- The selected nonzero mode supplies a grid point for the strict rate estimate. -/
theorem momentumRate_pos : 0 < data.momentumRate := by
  obtain ⟨p, _⟩ := closure.mode_nonzero
  exact (data.momentumRate_pos_and_degreeTwoRate_lt p closure.degreeTwoRate_pos).1

/-- Fixed-radius finite analogue of Sohn, Lee and Lee, PRL 132, 246301 (2024),
Eq. (4). In this supplied quasistationary closure the time multiplying the
matrix coefficient is `τₘ / γₒ`, where `γₒ = τₘ / τ₂ = I₂ / I₁`. Neither
a Fermi-surface replacement nor a microscopic weak-scattering limit is assumed
to follow from the angular moments. -/
theorem polarization_eq_exp_momentumScatteringTime (t : ℝ) :
    let _hℏ := closure.hbar_pos
    let h₁ := closure.momentumRate_pos
    let h₂ := closure.degreeTwoRate_pos
    let _hγ : 0 < angularRateRatio data.momentumRate data.degreeTwoRate h₁.ne' :=
      div_pos h₂ h₁
    closure.polarization t = closure.polarization 0 *
      Real.exp (-((2 * r ^ 4 / (15 * ℏ ^ 2)) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) /
        angularRateRatio data.momentumRate data.degreeTwoRate h₁.ne' *
          data.momentumRate⁻¹ * t)) := by
  intro hℏ h₁ _h₂ _hγ
  letI : NeZero ℏ := ⟨hℏ.ne'⟩
  have hcancel (x : ℝ) :
      x / angularRateRatio data.momentumRate data.degreeTwoRate h₁.ne' *
        data.momentumRate⁻¹ = x * data.degreeTwoRate⁻¹ := by
    rw [angularRateRatio, div_div_eq_mul_div, div_eq_mul_inv,
      mul_right_comm x data.momentumRate, mul_assoc _ data.momentumRate,
      mul_inv_cancel₀ h₁.ne', mul_one]
  rw [closure.polarization_eq_exp, orbitalRate_eq, hcancel]

end QuasistationaryOrbitalKineticClosure

end QuantumTheory.Models.OrbitalRelaxation
