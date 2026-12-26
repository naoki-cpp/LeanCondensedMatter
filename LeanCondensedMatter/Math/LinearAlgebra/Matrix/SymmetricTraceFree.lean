import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Symmetric trace-free tensors in three dimensions -/

namespace Matrix

variable (K : Type*) [CommRing K]

/-- The space of symmetric trace-free rank-two tensors in Cartesian coordinates. -/
def symmetricTraceFree : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {A | Aᵀ = A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, ta⟩ ⟨hb, tb⟩
    simp [transpose_add, ha, hb, ta, tb]
  smul_mem' := by
    rintro c A ⟨ha, ta⟩
    simp [transpose_smul, ha, ta]

/-- Independent entries in the order xx, yy, yz, zx, xy. -/
def symmetricTraceFreeCoords : symmetricTraceFree K ≃ₗ[K] (Fin 5 → K) where
  toFun A := ![A.val 0 0, A.val 1 1, A.val 2 1, A.val 0 2, A.val 1 0]
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl
  invFun q := ⟨!![q 0, q 4, q 3; q 4, q 1, q 2; q 3, q 2, -q 0 - q 1], by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [trace, Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]⟩
  left_inv A := by
    have h (i j : Fin 3) : A.val j i = A.val i j :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j) A.property.1
    have ht := A.property.2
    simp only [trace, Fin.sum_univ_three, diag_apply] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h 0 1, h 1 2, h 2 0]
    linear_combination -ht
  right_inv q := by funext i; fin_cases i <;> rfl

theorem finrank_symmetricTraceFree [StrongRankCondition K] :
    Module.finrank K (symmetricTraceFree K) = 5 := by
  rw [(symmetricTraceFreeCoords K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Matrix
