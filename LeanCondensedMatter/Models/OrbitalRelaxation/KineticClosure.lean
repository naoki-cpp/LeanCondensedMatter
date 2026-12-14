import LeanCondensedMatter.Math.Analysis.ODE
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import LeanCondensedMatter.Math.Geometry.FiniteAngularKernel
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

open FiniteAngularKernel

variable {Ω : Type*} [Fintype Ω]

/-- Positive quadrupole loss forces strict transport loss and strict
`I₂ < 3 I₁` already at the level of angular moments. Equality would require
exclusively forward scattering at the chosen incoming direction. -/
theorem momentumRate_pos_and_angularRateRatio_mem_Ioo (data : AngularKernelMoments Ω)
    (p : Ω) (h₂pos : 0 < data.degreeTwoRate) :
    0 < data.momentumRate ∧ angularRateRatio data.momentumRate data.degreeTwoRate ∈ Set.Ioo 0 3 := by
  let μ (q : Ω) := ∑ k, data.direction p k * data.direction q k
  have proj (f : Ω → ℝ) :
      ∑ q, data.kernel p q * (f q * μ q) =
        ∑ k, data.direction p k * ∑ q, data.kernel p q * (f q * data.direction q k) := by
    simp only [μ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have unit (a : ℝ) : ∑ k, data.direction p k * (a * data.direction p k) = a := by
    simp_rw [mul_left_comm (data.direction p _) a, ← sq, ← Finset.mul_sum, data.unit_direction, mul_one]
  have h₁ := proj (fun _ => 1)
  simp only [one_mul, data.first_moment, unit] at h₁
  have cross (k : Fin 3) :
      ∑ q, data.kernel p q * (μ q * data.direction q k) =
        (data.degreeTwoRate / 3 + data.secondCoefficient) * data.direction p k := by
    simp_rw [mul_comm (μ _) (data.direction _ k)]
    rw [proj (fun q => data.direction q k)]
    simp only [data.second_moment, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [← mul_assoc data.secondCoefficient, unit]
    unfold AngularKernelMoments.degreeTwoRate
    ring
  have h₂ := proj μ
  simp_rw [cross, unit] at h₂
  have h : 0 < ∑ q, data.kernel p q * (1 - μ q) ^ 2 := by
    have hn (q : Ω) (_ : q ∈ Finset.univ) := mul_nonneg (data.kernel_nonneg p q) (sq_nonneg (1 - μ q))
    refine lt_of_le_of_ne (Finset.sum_nonneg hn) fun hz => ?_
    have he : ∑ q, data.kernel p q * (μ q * μ q) = data.totalRate := by
      rw [← data.total_moment p]
      refine Finset.sum_congr rfl fun q hq => ?_
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz.symm q hq) with h | h
      · rw [h, zero_mul]
      · rw [← sub_eq_zero.mp (sq_eq_zero_iff.mp h), one_mul, mul_one]
    unfold AngularKernelMoments.degreeTwoRate at h₂ h₂pos
    linarith
  simp only [sq, mul_sub, mul_one, one_mul, sub_mul, Finset.sum_sub_distrib] at h
  have bound : data.degreeTwoRate < 3 * data.momentumRate := by
    unfold AngularKernelMoments.degreeTwoRate at h₂ ⊢
    unfold AngularKernelMoments.momentumRate
    linarith [data.total_moment p]
  have hpos : 0 < data.momentumRate := by linarith
  exact ⟨hpos, div_pos h₂pos hpos, (div_lt_iff₀ hpos).mpr bound⟩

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
        (fun q => quadrupoleAmplitude t * quadrupoleMode data.direction i j q) p =
      -(polarization t) * quadrupoleMode data.direction i j p
  /-- Phenomenological orbital-to-quadrupole coupling, with the *proved*
  matrix coefficient and finite quartic cubature. This is not a microscopic
  kinetic equation derived from the Hamiltonian. -/
  polarization_dynamics : ∀ t,
    HasDerivAt polarization
      (-(evenQuarticCubature r (orbitalDoubleCommutator axis c₁ c₂) / ℏ ^ 2 *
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
  rw [finiteCollision_const_mul, data.collision_quadrupole] at hs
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
    HasDerivAt closure.polarization
      (-(orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r *
          closure.polarization t)) t := by
  convert closure.polarization_dynamics t using 1
  rw [closure.quadrupoleAmplitude_eq t, orbitalRate]
  ring

/-- The finite quasistationary closure has a unique global polarization
trajectory determined by its value at time zero. This statement is conditional
on the closure holding at every real time, not an unconditional material law. -/
theorem polarization_eq_exp (t : ℝ) :
    closure.polarization t =
      closure.polarization 0 *
        Real.exp (-(orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r * t)) := by
  let rate := orbitalRate axis ℏ (data.degreeTwoRate⁻¹) c₁ c₂ r
  simpa only [smul_eq_mul, mul_neg, ← Real.exp_eq_exp_ℝ, mul_comm] using
    NormedSpace.eq_exp_smul_initial_of_hasDerivAt (-rate) closure.polarization
      (fun s => by simpa only [smul_eq_mul, neg_mul] using closure.hasDerivAt_polarization s) t

/-- Fixed-radius finite analogue of Sohn, Lee and Lee, PRL 132, 246301 (2024),
Eq. (4). In this supplied quasistationary closure the time multiplying the
matrix coefficient is `τₘ / γₒ`, where `γₒ = τₘ / τ₂ = I₂ / I₁`. Neither
a Fermi-surface replacement nor a microscopic weak-scattering limit is assumed
to follow from the angular moments. -/
theorem polarization_eq_exp_momentumScatteringTime (t : ℝ) :
    closure.polarization t = closure.polarization 0 *
      Real.exp (-((2 * r ^ 4 / (15 * ℏ ^ 2)) * (2 * c₁ ^ 2 + 3 * c₂ ^ 2) /
        angularRateRatio data.momentumRate data.degreeTwoRate *
          data.momentumRate⁻¹ * t)) := by
  obtain ⟨p, _⟩ := closure.mode_nonzero
  have h := (momentumRate_pos_and_angularRateRatio_mem_Ioo data p closure.degreeTwoRate_pos).1
  rw [closure.polarization_eq_exp, orbitalRate_eq, angularRateRatio,
    ← inv_div_inv data.momentumRate data.degreeTwoRate, div_div_eq_mul_div,
    div_mul_cancel₀ _ (inv_ne_zero h.ne')]

end QuasistationaryOrbitalKineticClosure

end QuantumTheory.Models.OrbitalRelaxation
