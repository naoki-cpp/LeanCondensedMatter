/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Integral two-dimensional reflections

Arithmetic normal forms and integral eigendirections, independent of Gram metrics.
Baake and Roberts, *Reversing symmetry group of Gl(2, Z) and PGl(2, Z) matrices*,
J. Phys. A 30 (1997), Lemma 4, gives the two full integral conjugacy classes of
trace-zero determinant-minus-one matrices. The shear-conjugacy result below treats
only the fixed-first-vector representatives; it does not prove the full classification.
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
parity of the upper triangular representative under integral shear conjugation. -/
theorem integer_fixedFirst_reflection_shear_conjugation (k n : ℤ) :
    (!![1, -n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![1, k; 0, -1] * !![1, n; 0, 1] =
      !![1, k + 2 * n; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Two fixed-first-vector integral reflections are conjugate by an integral
shear exactly when their shear coefficients have the same parity.
Taking the second coefficient to be the first modulo two gives the
representatives with coefficient zero or one. -/
theorem integer_fixedFirst_reflection_shear_conjugate_iff (k l : ℤ) :
    (∃ n : ℤ,
      (!![1, -n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
        !![1, k; 0, -1] * !![1, n; 0, 1] = !![1, l; 0, -1]) ↔
      k % 2 = l % 2 := by
  constructor
  · rintro ⟨n, h⟩
    rw [integer_fixedFirst_reflection_shear_conjugation] at h
    have heq : k + 2 * n = l := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    omega
  · intro h
    refine ⟨l / 2 - k / 2, ?_⟩
    rw [integer_fixedFirst_reflection_shear_conjugation]
    have heq : k + 2 * (l / 2 - k / 2) = l := by omega
    rw [heq]

/-- A trace-zero determinant-minus-one integral matrix has a nonzero
integer vector fixed by its action. The eigenvector is constructed
from a nonzero vector in the image of `A + 1`, using the involution identity.
The negative eigendirection follows by applying this result to `-A`. -/
theorem integer_trace_zero_det_neg_one_fixed_vector
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hTrace : A.trace = 0) (hDet : A.det = -1) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ A.mulVec v = v := by
  have hsq : A * A = 1 := by
    simpa only [pow_two] using A.sq_eq_one_of_trace_zero_det_neg_one hTrace hDet
  have hne : A + 1 ≠ 0 := by
    intro h
    have ht := congrArg Matrix.trace h
    simp [Matrix.trace_add, hTrace] at ht
  have hex : ∃ v : Fin 2 → ℤ, (A + 1).mulVec v ≠ 0 := by
    by_contra! h
    apply hne
    exact Matrix.ext_iff_mulVec.mpr (fun v => by simpa using h v)
  obtain ⟨v, hv⟩ := hex
  refine ⟨(A + 1).mulVec v, hv, ?_⟩
  rw [Matrix.mulVec_mulVec, mul_add, hsq, mul_one, add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ)]

end

end Matrix
