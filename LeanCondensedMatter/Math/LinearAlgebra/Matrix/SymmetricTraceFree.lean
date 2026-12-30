import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Symmetric trace-free tensors in three dimensions -/

namespace Matrix

variable (K : Type*) [CommRing K]

/-- The space of symmetric trace-free rank-two tensors in Cartesian coordinates. -/
def symmetricTraceFree : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  LinearMap.eqLocus (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap LinearMap.id ⊓
    LinearMap.ker (traceLinearMap (Fin 3) K K)

theorem mem_symmetricTraceFree {A : Matrix (Fin 3) (Fin 3) K} :
    A ∈ symmetricTraceFree K ↔ Aᵀ = A ∧ A.trace = 0 := Iff.rfl

/-- Read the five Cartesian entries shared by tensors and multipole coordinates. -/
def cartesianTensorEntries {R : Type*} (A : Matrix (Fin 3) (Fin 3) R) : Fin 5 → R :=
  ![A 0 0, A 1 1, A 2 1, A 0 2, A 1 0]

/-- Independent entries in the order xx, yy, yz, zx, xy. -/
def symmetricTraceFreeCoords : symmetricTraceFree K ≃ₗ[K] (Fin 5 → K) where
  toFun A := cartesianTensorEntries A.val
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl
  invFun q := ⟨!![q 0, q 4, q 3; q 4, q 1, q 2; q 3, q 2, -q 0 - q 1], by
    rw [mem_symmetricTraceFree]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [trace, Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]⟩
  left_inv A := by
    have h (i j : Fin 3) : A.val j i = A.val i j :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i j) A.property.1
    have ht : A.val.trace = 0 := A.property.2
    simp only [trace, Fin.sum_univ_three, diag_apply] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cartesianTensorEntries, h 0 1, h 1 2, h 2 0]
    linear_combination -ht
  right_inv q := by funext i; fin_cases i <;> rfl

instance : Module.Finite K (symmetricTraceFree K) :=
  Module.Finite.equiv (symmetricTraceFreeCoords K).symm

theorem finrank_symmetricTraceFree [StrongRankCondition K] :
    Module.finrank K (symmetricTraceFree K) = 5 := by
  rw [(symmetricTraceFreeCoords K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Matrix
