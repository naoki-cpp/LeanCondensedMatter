import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Planar spinor rotations

Diagonal spinor representatives of planar rotations, their action on Pauli axes, and
polar-matrix conjugation identities.
-/

namespace InternalSpace

noncomputable section

/-- Diagonal spinor representative of an in-plane rotation through `angle`. -/
def inPlaneSpinRotation (angle : ℝ) : PauliMatrix :=
  Matrix.diagonal ![1, (Real.cos angle : ℂ) + Complex.I * (Real.sin angle : ℂ)]

private theorem inPlaneSpinRotation_phases_mul (angle : ℝ) :
    ((Real.cos angle : ℂ) + Complex.I * (Real.sin angle : ℂ)) *
      ((Real.cos angle : ℂ) - Complex.I * (Real.sin angle : ℂ)) = 1 := by
  calc
    _ = Complex.exp ((angle : ℂ) * Complex.I) *
        Complex.exp (-(angle : ℂ) * Complex.I) := by
      rw [mul_comm Complex.I (Real.sin angle : ℂ)]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I,
        Complex.cos_sub_sin_I]
    _ = 1 := by rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- The spinor rotations are mutual inverses. -/
theorem inPlaneSpinRotation_mul_inverse (angle : ℝ) :
    inPlaneSpinRotation angle * inPlaneSpinRotation (-angle) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inPlaneSpinRotation]
  simpa [sub_eq_add_neg] using inPlaneSpinRotation_phases_mul angle

/-- Entrywise conjugation by the diagonal in-plane spinor multiplies each
matrix entry by the corresponding left and right spinor phases.
This avoids expanding a full matrix product in Fourier-kernel proofs. -/
theorem inPlaneSpinRotation_conjugate_apply
    (angle : ℝ) (M : PauliMatrix) (i j : Fin 2) :
    (inPlaneSpinRotation angle * M * inPlaneSpinRotation (-angle)) i j =
      inPlaneSpinRotation angle i i * M i j *
        inPlaneSpinRotation (-angle) j j := by
  simp only [inPlaneSpinRotation,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]

/-- Conjugation by the diagonal spinor fixes every diagonal entry. -/
theorem inPlaneSpinRotation_conjugate_diagonal
    (angle : ℝ) (M : PauliMatrix) (i : Fin 2) :
    (inPlaneSpinRotation angle * M * inPlaneSpinRotation (-angle)) i i = M i i := by
  have h := inPlaneSpinRotation_conjugate_apply angle (1 : PauliMatrix) i i
  rw [mul_one, inPlaneSpinRotation_mul_inverse] at h
  simp only [Matrix.one_apply_eq, mul_one] at h
  rw [inPlaneSpinRotation_conjugate_apply, mul_right_comm, ← h, one_mul]

/-- Rotation on the semantic Pauli axes; the third axis is invariant. -/
theorem inPlaneSpinRotation_pauliBasis (axis : PauliAxis) (angle : ℝ) :
    inPlaneSpinRotation angle * pauliBasis axis * inPlaneSpinRotation (-angle) =
      pauliAxisComponent axis
        ((Real.cos angle : ℂ) • pauliX + (Real.sin angle : ℂ) • pauliY)
        (-(Real.sin angle : ℂ) • pauliX + (Real.cos angle : ℂ) • pauliY)
        pauliZ := by
  cases axis <;> simp only [pauliBasis, pauliAxisComponent]
  case z =>
    ext i j
    by_cases hij : i = j
    · subst j
      exact inPlaneSpinRotation_conjugate_diagonal angle pauliZ i
    · rw [inPlaneSpinRotation_conjugate_apply]
      have hz : pauliZ i j = 0 := by
        fin_cases i <;> fin_cases j <;> simp_all [pauliZ]
      rw [hz, mul_zero, zero_mul]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inPlaneSpinRotation, pauliX, pauliY, smul_eq_mul] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Polar Pauli matrix with a single radial in-plane coefficient. -/
def polarPauliMatrix (a b d : ℂ) (θ : ℝ) : PauliMatrix :=
  a • (1 : PauliMatrix) +
    (((Real.cos θ : ℝ) : ℂ) * b) • pauliX +
    (((Real.sin θ : ℝ) : ℂ) * b) • pauliY +
    d • pauliZ

/-- Polar Pauli matrices are conjugate to their radial-axis specialization
under the in-plane spinor rotation. -/
theorem polarPauliMatrix_eq_spinRotation (a b d : ℂ) (angle : ℝ) :
    polarPauliMatrix a b d angle =
      inPlaneSpinRotation angle * polarPauliMatrix a b d 0 *
        inPlaneSpinRotation (-angle) := by
  rw [show polarPauliMatrix a b d 0 = a • (1 : PauliMatrix) + b • pauliX + d • pauliZ by
    simp [polarPauliMatrix]]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hx := inPlaneSpinRotation_pauliBasis .x angle
  have hz := inPlaneSpinRotation_pauliBasis .z angle
  simp only [pauliBasis, pauliAxisComponent] at hx hz
  rw [mul_one, inPlaneSpinRotation_mul_inverse, hx, hz]
  unfold polarPauliMatrix
  module

end

end InternalSpace
