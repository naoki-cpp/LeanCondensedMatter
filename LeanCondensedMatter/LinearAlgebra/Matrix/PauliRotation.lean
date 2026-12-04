import LeanCondensedMatter.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- Inverse spinor rotation, obtained by reversing the angle. -/
abbrev inPlaneSpinRotationInverse (angle : ℝ) : PauliMatrix :=
  inPlaneSpinRotation (-angle)

private theorem inPlaneSpinRotation_phases_mul (angle : ℝ) :
    ((((Real.cos angle : ℝ) : ℂ) + Complex.I * ((Real.sin angle : ℝ) : ℂ)) *
      (((Real.cos angle : ℝ) : ℂ) - Complex.I * ((Real.sin angle : ℝ) : ℂ))) = 1 := by
  have htrig :
      (((Real.cos angle : ℝ) : ℂ) ^ 2) +
        (((Real.sin angle : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq angle
  calc
    _ = (((Real.cos angle : ℝ) : ℂ) ^ 2) -
        Complex.I ^ 2 * (((Real.sin angle : ℝ) : ℂ) ^ 2) := by ring
    _ = (((Real.cos angle : ℝ) : ℂ) ^ 2) +
        (((Real.sin angle : ℝ) : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    _ = 1 := htrig

/-- The spinor rotations are mutual inverses. -/
theorem inPlaneSpinRotation_mul_inverse (angle : ℝ) :
    inPlaneSpinRotation angle * inPlaneSpinRotationInverse angle = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inPlaneSpinRotation, inPlaneSpinRotationInverse, Matrix.diagonal_mul_diagonal]
  simpa [sub_eq_add_neg] using inPlaneSpinRotation_phases_mul angle

/-- The inverse spinor can also be placed on the left. -/
theorem inPlaneSpinRotationInverse_mul (angle : ℝ) :
    inPlaneSpinRotationInverse angle * inPlaneSpinRotation angle = 1 := by
  simpa only [inPlaneSpinRotationInverse, neg_neg] using
    inPlaneSpinRotation_mul_inverse (-angle)

/-- Entrywise conjugation by the diagonal in-plane spinor multiplies each
matrix entry by the corresponding left and right spinor phases.
This avoids expanding a full matrix product in Fourier-kernel proofs. -/
theorem inPlaneSpinRotation_conjugate_apply
    (angle : ℝ) (M : PauliMatrix) (i j : Fin 2) :
    (inPlaneSpinRotation angle * M * inPlaneSpinRotationInverse angle) i j =
      inPlaneSpinRotation angle i i * M i j *
        inPlaneSpinRotationInverse angle j j := by
  simp only [inPlaneSpinRotationInverse, inPlaneSpinRotation,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]

/-- Conjugation by the diagonal spinor fixes every diagonal entry. -/
theorem inPlaneSpinRotation_conjugate_diagonal
    (angle : ℝ) (M : PauliMatrix) (i : Fin 2) :
    (inPlaneSpinRotation angle * M * inPlaneSpinRotationInverse angle) i i = M i i := by
  have h := inPlaneSpinRotation_conjugate_apply angle (1 : PauliMatrix) i i
  rw [mul_one, inPlaneSpinRotation_mul_inverse] at h
  simp only [Matrix.one_apply_eq, mul_one] at h
  rw [inPlaneSpinRotation_conjugate_apply, mul_right_comm, ← h, one_mul]

/-- Rotating the Pauli-x axis produces the polar in-plane Pauli direction. -/
private theorem inPlaneSpinRotation_pauliX (angle : ℝ) :
    inPlaneSpinRotation angle * pauliX * inPlaneSpinRotationInverse angle =
      (((Real.cos angle : ℝ) : ℂ)) • pauliX +
        (((Real.sin angle : ℝ) : ℂ)) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inPlaneSpinRotation_conjugate_apply, inPlaneSpinRotation,
      inPlaneSpinRotationInverse, pauliX, pauliY, smul_eq_mul]
  all_goals ring_nf

/-- Rotating the Pauli-y axis gives its oriented orthogonal partner. -/
private theorem inPlaneSpinRotation_pauliY (angle : ℝ) :
    inPlaneSpinRotation angle * pauliY * inPlaneSpinRotationInverse angle =
      -(((Real.sin angle : ℝ) : ℂ)) • pauliX +
        (((Real.cos angle : ℝ) : ℂ)) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inPlaneSpinRotation_conjugate_apply, inPlaneSpinRotation,
      inPlaneSpinRotationInverse, pauliX, pauliY, smul_eq_mul]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- The third Pauli axis is invariant under in-plane spinor rotation. -/
private theorem inPlaneSpinRotation_pauliZ (angle : ℝ) :
    inPlaneSpinRotation angle * pauliZ * inPlaneSpinRotationInverse angle = pauliZ := by
  ext i j
  by_cases hij : i = j
  · subst j
    exact inPlaneSpinRotation_conjugate_diagonal angle pauliZ i
  · rw [inPlaneSpinRotation_conjugate_apply]
    have hz : pauliZ i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [pauliZ]
    rw [hz, mul_zero, zero_mul]

/-- Inverse rotation on the semantic Pauli axes, including the invariant z axis. -/
theorem inPlaneSpinRotationInverse_pauliBasis (axis : PauliAxis) (angle : ℝ) :
    inPlaneSpinRotationInverse angle * pauliBasis axis * inPlaneSpinRotation angle =
      pauliAxisComponent axis
        ((((Real.cos angle : ℝ) : ℂ)) • pauliX -
          (((Real.sin angle : ℝ) : ℂ)) • pauliY)
        ((((Real.sin angle : ℝ) : ℂ)) • pauliX +
          (((Real.cos angle : ℝ) : ℂ)) • pauliY)
        pauliZ := by
  cases axis
  · simpa [pauliBasis, pauliAxisComponent, inPlaneSpinRotationInverse, neg_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
      (inPlaneSpinRotation_pauliX (-angle))
  · simpa [pauliBasis, pauliAxisComponent, inPlaneSpinRotationInverse, neg_neg, Real.cos_neg, Real.sin_neg] using
      (inPlaneSpinRotation_pauliY (-angle))
  · simpa [pauliBasis, pauliAxisComponent, inPlaneSpinRotationInverse, neg_neg] using inPlaneSpinRotation_pauliZ (-angle)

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
        inPlaneSpinRotationInverse angle := by
  rw [show polarPauliMatrix a b d 0 = a • (1 : PauliMatrix) + b • pauliX + d • pauliZ by
    simp [polarPauliMatrix]]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [mul_one, inPlaneSpinRotation_mul_inverse, inPlaneSpinRotation_pauliX,
    inPlaneSpinRotation_pauliZ]
  unfold polarPauliMatrix
  module

end

end InternalSpace
