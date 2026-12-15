import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian

set_option linter.style.header false

/-!
# Bounded-operator realization of the massive-Dirac model

The clean massive-Dirac model is defined first by explicit `2 × 2` matrices. This module owns the
model-level passage from those matrices to bounded operators on the canonical two-level Hilbert
space. It supplies the bounded Hamiltonian, velocity and current vertices, their self-adjointness,
and the in-plane current-combination API. The common Pauli operators belong to
`Math.OperatorAlgebra.Pauli`. The finite-dimensional matrix/operator trace transport is
provided by `OperatorAlgebra.FiniteTrace`.

No Kubo–Bastin or Středa kernel is defined here. Response-specific trace identities and energy
representations remain downstream of this model realization.
-/

namespace QuantumTheory.Models.MassiveDirac

open InternalSpace

noncomputable section

open QuantumTheory

/-- Canonical two-level Hilbert space on which the massive-Dirac matrices act. -/
abbrev DiracHilbert := EuclideanSpace ℂ (Fin 2)

/-- The clean massive-Dirac Hamiltonian as a bounded operator. -/
noncomputable def hamiltonianOperator (v m px py : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (hamiltonian v m px py)

/-- Massive-Dirac velocity as a bounded operator in direction `μ`. -/
noncomputable def velocityOperator
    (direction : Fin 2) (v : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (velocity direction v)

/-- Direction-indexed bounded adapter for the massive-Dirac charge-current vertex `j_μ = -e v_μ`. -/
noncomputable def currentOperator
    (direction : Fin 2) (e v : ℝ) : DiracHilbert →L[ℂ] DiracHilbert :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (current direction e v)

/-- The bounded current vertex is electron charge times the bounded velocity in either direction. -/
@[simp]
theorem currentOperator_eq_charge_smul_velocityOperator
    (direction : Fin 2) (e v : ℝ) :
    currentOperator direction e v = (((-e : ℝ) : ℂ)) • velocityOperator direction v := by
  unfold currentOperator velocityOperator current
  rw [map_smul]

/-- Physical in-plane current vertex with direction-indexed coefficients. -/
noncomputable def inPlaneCurrentOperator
    (e v : ℝ) (coefficients : Fin 2 → ℂ) : DiracHilbert →L[ℂ] DiracHilbert :=
  coefficients 0 • currentOperator 0 e v + coefficients 1 • currentOperator 1 e v

/-- The operator realization is continuous in the complete in-plane coefficient vector. -/
theorem continuous_inPlaneCurrentOperator (e v : ℝ) : Continuous (inPlaneCurrentOperator e v) := by
  unfold inPlaneCurrentOperator
  fun_prop

/-- The physical in-plane current is the charge-velocity scale multiplying the corresponding
in-plane Pauli vertex. -/
theorem inPlaneCurrentOperator_eq_chargeVelocity_smul_inPlanePauliOperator
    (e v : ℝ) (coefficients : Fin 2 → ℂ) :
    inPlaneCurrentOperator e v coefficients =
      ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) • inPlanePauliOperator coefficients := by
  rw [inPlaneCurrentOperator,
    currentOperator_eq_charge_smul_velocityOperator,
    currentOperator_eq_charge_smul_velocityOperator]
  unfold velocityOperator velocity
  rw [inPlanePauliOperator_apply]
  rw [map_smul, map_smul]
  simp [inPlanePauli, inPlanePauliAxis, InternalSpace.pauliBasis]
  module

/-- The explicit massive-Dirac Hamiltonian matrix is Hermitian. -/
theorem hamiltonian_isHermitian (v m px py : ℝ) :
    (hamiltonian v m px py).IsHermitian := by
  rw [hamiltonian_eq_pauliCombination]
  let u : PauliAxis → ℝ
    | .x => v * px
    | .y => v * py
    | .z => m
  have hcoefficients :
      diracPauliCoefficients v m px py = fun axis => (u axis : ℂ) := by
    funext axis
    cases axis <;> rfl
  rw [hcoefficients]
  exact InternalSpace.pauliCombination_ofReal_isHermitian u

/-- The velocity matrix is Hermitian in either in-plane direction. -/
theorem velocity_isHermitian (direction : Fin 2) (v : ℝ) :
    (velocity direction v).IsHermitian := by
  unfold velocity
  exact (InternalSpace.pauliBasis_isHermitian (inPlanePauliAxis direction)).smul (by simp [isSelfAdjoint_iff])

/-- The charge-current matrix is Hermitian in either in-plane direction. -/
theorem current_isHermitian (direction : Fin 2) (e v : ℝ) :
    (current direction e v).IsHermitian := by
  unfold current
  exact (velocity_isHermitian direction v).smul (by simp [isSelfAdjoint_iff])

/-- Transporting the Hermitian Hamiltonian through `(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))` gives a self-adjoint
bounded operator. -/
theorem hamiltonianOperator_isSelfAdjoint (v m px py : ℝ) :
    IsSelfAdjoint (hamiltonianOperator v m px py) := by
  exact (hamiltonian_isHermitian v m px py).isSelfAdjoint.map
    (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert))

/-- The direction-indexed velocity operator is self-adjoint. -/
theorem velocityOperator_isSelfAdjoint (direction : Fin 2) (v : ℝ) :
    IsSelfAdjoint (velocityOperator direction v) := by
  exact (velocity_isHermitian direction v).isSelfAdjoint.map
    (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert))

/-- The direction-indexed current operator is self-adjoint. -/
theorem currentOperator_isSelfAdjoint (direction : Fin 2) (e v : ℝ) :
    IsSelfAdjoint (currentOperator direction e v) := by
  exact (current_isHermitian direction e v).isSelfAdjoint.map
    (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert))

end

end QuantumTheory.Models.MassiveDirac
