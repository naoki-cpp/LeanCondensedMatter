/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Integral two-dimensional reflections

Arithmetic normal forms and integral eigendirections, independent of Gram metrics.
-/

namespace Matrix

noncomputable section

/-- An integral matrix of determinant minus one fixing the first
primitive basis vector is necessarily a shear-reflection. No metric
hypothesis is needed for this arithmetic normal form. -/
theorem integer_fixedFirst_reflection_normalform
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hFirst : A 0 0 = 1 ∧ A 1 0 = 0)
    (hDet : A.det = -1) :
    A = !![1, A 0 1; 0, -1] := by
  have h11 : A 1 1 = -1 := by
    simpa [Matrix.det_fin_two, hFirst.1, hFirst.2] using hDet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hFirst.1, hFirst.2, h11]

/-- Conjugating a shear-reflection by an integral shear changes its shear
coefficient by an even integer. This arithmetic identity exposes the
parity invariant distinguishing the two integral reflection classes. -/
theorem integer_fixedFirst_reflection_shear_conjugation (k n : ℤ) :
    (!![1, -n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![1, k; 0, -1] * !![1, n; 0, 1] =
      !![1, k + 2 * n; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Every integer reflection fixing the first vector is shear-conjugate
to one with coefficient zero or one. Thus the integer conjugacy class
depends only on the shear coefficient modulo two. -/
theorem integer_fixedFirst_reflection_parity_normalform (k : ℤ) :
    ∃ n : ℤ,
      (!![1, -n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
          !![1, k; 0, -1] * !![1, n; 0, 1] =
        !![1, k % 2; 0, -1] ∧
      (k % 2 = 0 ∨ k % 2 = 1) := by
  refine ⟨-(k / 2), ?_, ?_⟩
  · rw [integer_fixedFirst_reflection_shear_conjugation]
    have hk : k + 2 * (-(k / 2)) = k % 2 := by omega
    rw [hk]
  · omega

/-- A trace-zero determinant-minus-one integral matrix has a nonzero
integer vector fixed by its action. The eigenvector is constructed
directly from the entries, without extending scalars to the reals. -/
theorem integer_trace_zero_det_neg_one_fixed_vector
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hTrace : A.trace = 0) (hDet : A.det = -1) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ A.mulVec v = v := by
  have ht : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using hTrace
  have hd : A 1 1 = -(A 0 0) := by omega
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = -1 := by
    simpa [Matrix.det_fin_two] using hDet
  have hquad : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 1 := by
    rw [hd] at hdet
    nlinarith
  by_cases ha : A 0 0 = -1
  · let v : Fin 2 → ℤ := ![A 0 1, 1 - A 0 0]
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have hv1 := congrArg (fun w : Fin 2 → ℤ => w 1) hv
      change 1 - A 0 0 = 0 at hv1
      omega
    · funext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change A 0 0 * A 0 1 + A 0 1 * (1 - A 0 0) = A 0 1
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change A 1 0 * A 0 1 + A 1 1 * (1 - A 0 0) = 1 - A 0 0
        rw [hd]
        nlinarith [hquad]
  · let v : Fin 2 → ℤ := ![A 0 0 + 1, A 1 0]
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have hv0 := congrArg (fun w : Fin 2 → ℤ => w 0) hv
      change A 0 0 + 1 = 0 at hv0
      omega
    · funext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change A 0 0 * (A 0 0 + 1) + A 0 1 * A 1 0 = A 0 0 + 1
        nlinarith [hquad]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        change A 1 0 * (A 0 0 + 1) + A 1 1 * A 1 0 = A 1 0
        rw [hd]
        ring

/-- The same integral reflection also has a nonzero integer vector
reversed by its action. The two eigendirections provide the arithmetic
starting point for classifying arbitrary planar reflections. -/
theorem integer_trace_zero_det_neg_one_reversed_vector
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hTrace : A.trace = 0) (hDet : A.det = -1) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ A.mulVec v = -v := by
  have ht : (-A).trace = 0 := by
    have ht := hTrace
    simp only [Matrix.trace_fin_two, Matrix.neg_apply] at ht ⊢
    omega
  have hd : (-A).det = -1 := by
    simpa [Matrix.det_fin_two] using hDet
  obtain ⟨v, hv, hAv⟩ := integer_trace_zero_det_neg_one_fixed_vector (-A) ht hd
  refine ⟨v, hv, ?_⟩
  funext i
  have hi := congrFun hAv i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢
  linarith

end

end Matrix
