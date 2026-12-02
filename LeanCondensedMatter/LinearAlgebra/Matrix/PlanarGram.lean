/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.LinearAlgebra.Matrix.IntegralReflection
import LeanCondensedMatter.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Planar Gram matrix constraints

Planar rotations and reflections impose explicit constraints on a symmetric Gram matrix.
The identities depend only on matrix entries and not on lattice reduction.
-/

namespace Matrix

noncomputable section


/-- For a symmetric planar Gram matrix, an integral basis-axis reflection
preserves the metric exactly when that basis is orthogonal. -/
theorem gram_axisReflection_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1];
      A.transpose * G * A = G) ↔ G 0 1 = 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro h
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- For a symmetric planar metric, the quarter-turn acts isometrically exactly
when the two primitive vectors are orthogonal and have equal squared lengths. -/
theorem gram_quarterTurn_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0];
      A.transpose * G * A = G) ↔
      G 0 0 = G 1 1 ∧ G 0 1 = 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    constructor <;> linarith
  · rintro ⟨hDiag, hOff⟩
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- For a symmetric planar metric, the order-six integral rotation acts
isometrically exactly when the primitive basis has the hexagonal Gram form. -/
theorem gram_sixthTurn_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 1];
      A.transpose * G * A = G) ↔
      G 0 0 = G 1 1 ∧ 2 * G 0 1 = G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    constructor <;> linarith
  · rintro ⟨hDiag, hOff⟩
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The opposite orientation of the sixth-turn integral coordinate
matrix preserves a symmetric planar Gram metric exactly when the primitive
basis has equal squared lengths and a negative equilateral cross term. -/
theorem gram_sixthTurn_opposite_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 1];
      A.transpose * G * A = G) ↔
      G 0 0 = G 1 1 ∧ 2 * G 0 1 = -G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    constructor <;> linarith
  · rintro ⟨hDiag, hOff⟩
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Swapping two primitive basis vectors preserves a symmetric Gram matrix
exactly when they have equal squared lengths. This is the rhombic primitive-basis
condition relevant to the centered-rectangular Bravais class. It is not by
itself an exhaustive characterization of that class. -/
theorem gram_basisSwap_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0];
      A.transpose * G * A = G) ↔ G 0 0 = G 1 1 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have heq : G 1 1 = G 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    exact heq.symm
  · intro hDiag
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The shear-reflection `e₁ ↦ e₁`, `e₂ ↦ e₁ - e₂` is a Gram
isometry exactly when the primitive vectors meet the positive edge
`2 G₀₁ = G₀₀` of the Gauss size-reduction inequality. The integral
matrix is involutive and has determinant `-1`. -/
theorem gram_shearReflection_positive_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1];
      A.transpose * G * A = G) ↔ 2 * G 0 1 = G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro hOff
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The opposite shear-reflection `e₂ ↦ -e₁ - e₂` is an isometry
exactly on the negative size-reduction edge `2 G₀₁ = -G₀₀`. -/
theorem gram_shearReflection_negative_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, -1];
      A.transpose * G * A = G) ↔ 2 * G 0 1 = -G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro hOff
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- For an integral reflection fixing the first primitive vector,
Gram preservation forces twice the off-diagonal coefficient to be an
integer multiple of the first squared length. -/
theorem gram_fixedFirst_reflection_relation
    (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hFirst : A 0 0 = 1 ∧ A 1 0 = 0)
    (hDet : A.det = -1)
    (hInv :
      (A.map (Int.cast : ℤ → ℝ)).transpose * G *
        (A.map (Int.cast : ℤ → ℝ)) = G) :
    2 * G 0 1 = (A 0 1 : ℝ) * G 0 0 := by
  have h11 : A 1 1 = -1 := by
    have hNormal := integer_fixedFirst_reflection_normalform A hFirst hDet
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hNormal
    simpa using h
  have h01 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    hFirst.1, hFirst.2, h11] at h01
  linarith


end

end Matrix
