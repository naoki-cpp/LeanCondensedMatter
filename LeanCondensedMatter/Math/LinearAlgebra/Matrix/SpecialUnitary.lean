import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Exponentiating traceless skew-Hermitian matrices in dimension two -/

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- A traceless two-dimensional generator preserves the alternating area form.
Skew-adjointness additionally gives unitarity. -/
theorem exp_mem_specialUnitaryGroup_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ skewAdjoint _) (ht : A.trace = 0) :
    NormedSpace.exp A ∈ specialUnitaryGroup (Fin 2) ℂ := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hA, ?_⟩
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  rw [trace_fin_two] at ht
  have hd : A 1 1 = -A 0 0 := by linear_combination ht
  have h : SemiconjBy J A (-Aᵀ) := by
    unfold SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, hd]
  have he := h.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg, Matrix.exp_transpose] at he
  have e := congrArg (fun B => B 0 1) he
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at e
  rw [det_fin_two]
  linear_combination e

end Matrix
