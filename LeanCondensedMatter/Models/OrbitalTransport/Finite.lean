import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite two-orbital crystal-field torque

The orbitals are the two-dimensional internal `p_x/p_y` subspace.  In units
`ℏ = 1`, the dimensionless local orbital polarization is `L_z = σ_y`, and
a crystal-field splitting `H_cf = Δ σ_z` generates

`i[H_cf,L_z] = 2Δ σ_x`.

A finite, closed collection of such sites with a nonzero *total* orbital
torque cannot absorb that torque into antisymmetric intersite bond currents.
This is a counterexample to universal torque-free orbital continuity, not a
claim about the physical orbital-current density in a real material.
-/

namespace QuantumTheory.Models.OrbitalTransport

open scoped BigOperators

/-- Onsite crystal-field splitting between two real orbitals. -/
noncomputable def crystalFieldHamiltonian (Δ : ℝ) : InternalSpace.PauliMatrix :=
  (Δ : ℂ) • InternalSpace.pauliZ

/-- The local Heisenberg torque `i[H_cf,L_z]` in units `ℏ = 1`. -/
noncomputable def crystalFieldOrbitalTorque (Δ : ℝ) : InternalSpace.PauliMatrix :=
  Complex.I •
    (crystalFieldHamiltonian Δ * QuantumTheory.planarOrbitalMatrix - QuantumTheory.planarOrbitalMatrix * crystalFieldHamiltonian Δ)

/-- Explicit nonconservation of local orbital angular momentum by the
crystal field, even in the absence of spin-orbit coupling. -/
theorem crystalFieldOrbitalTorque_eq (Δ : ℝ) :
    crystalFieldOrbitalTorque Δ = (2 * (Δ : ℂ)) • InternalSpace.pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crystalFieldOrbitalTorque, crystalFieldHamiltonian, QuantumTheory.planarOrbitalMatrix_eq_pauliY,
      InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ] <;> ring_nf <;> simp [pow_two, Complex.I_mul_I]

/-- The crystal-field torque is nonzero in a concrete two-orbital site. -/
theorem crystalFieldOrbitalTorque_one_ne_zero :
    crystalFieldOrbitalTorque 1 ≠ 0 := by
  intro h
  rw [crystalFieldOrbitalTorque_eq] at h
  have h01 := congrArg (fun M : InternalSpace.PauliMatrix => M 0 1) h
  norm_num [InternalSpace.pauliX] at h01

/-- On a closed singleton lattice, no antisymmetric bond flux can reproduce
the nonvanishing local crystal-field torque. -/
theorem singleton_crystalFieldOrbitalTorque_not_bondFlux :
    ¬ ∃ J : Fin 1 → Fin 1 → InternalSpace.PauliMatrix,
      (∀ x y, J x y = -J y x) ∧
        (∀ x, crystalFieldOrbitalTorque 1 = ∑ y : Fin 1, J x y) := by
  rintro ⟨J, hantisym, hbalance⟩
  apply crystalFieldOrbitalTorque_one_ne_zero
  rw [hbalance 0, Fintype.sum_unique]
  ext i j
  exact CharZero.eq_neg_self_iff.mp (congrArg (fun M : InternalSpace.PauliMatrix => M i j)
    (hantisym 0 0))

end QuantumTheory.Models.OrbitalTransport
