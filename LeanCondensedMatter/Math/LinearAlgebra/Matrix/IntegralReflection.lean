/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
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
trace-zero determinant-minus-one matrices. The triangularization below constructs
an oriented integral basis from a primitive fixed vector. Distinguishing the two
representatives under arbitrary integral conjugation is a separate step.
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
private theorem integer_trace_zero_det_neg_one_fixed_vector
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

/-- Every trace-zero determinant-minus-one integer matrix is conjugate by an
oriented unimodular basis change to a shear reflection. Divide a nonzero
fixed vector by the gcd of its coordinates and complete it to a determinant-one
matrix by Bézout's identity. The intertwining equation avoids a choice of
matrix inverse. -/
theorem integer_trace_zero_det_neg_one_triangularize
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hTrace : A.trace = 0) (hDet : A.det = -1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.det = 1 ∧
      ∃ k : ℤ, A * P = P * !![1, k; 0, -1] := by
  obtain ⟨v, hv, hAv⟩ := integer_trace_zero_det_neg_one_fixed_vector A hTrace hDet
  have hg : 0 < Int.gcd (v 0) (v 1) := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp h
    apply hv
    funext j
    fin_cases j
    · exact h0
    · exact h1
  obtain ⟨g, x, y, hgpos, hxy, hx, hy⟩ := Int.exists_gcd_one' hg
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hgpos)
  have h0 : A 0 0 * x + A 0 1 * y = x := by
    have h := congrFun hAv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx, hy] at h
    apply mul_right_cancel₀ hg0
    calc
      (A 0 0 * x + A 0 1 * y) * (g : ℤ) =
          A 0 0 * (x * (g : ℤ)) + A 0 1 * (y * (g : ℤ)) := by ring
      _ = x * (g : ℤ) := h
  have h1 : A 1 0 * x + A 1 1 * y = y := by
    have h := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx, hy] at h
    apply mul_right_cancel₀ hg0
    calc
      (A 1 0 * x + A 1 1 * y) * (g : ℤ) =
          A 1 0 * (x * (g : ℤ)) + A 1 1 * (y * (g : ℤ)) := by ring
      _ = y * (g : ℤ) := h
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  have hBez : x * a + y * b = 1 := by
    have h := Int.gcd_eq_gcd_ab x y
    rw [hxy] at h
    exact h.symm
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![x, -b; y, a]
  let Q : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; -y, x]
  have hP : P.det = 1 := by
    simp [P, Matrix.det_fin_two]
    nlinarith [hBez]
  have hQ : Q.det = 1 := by
    simp [Q, Matrix.det_fin_two]
    nlinarith [hBez]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hBez]
  have hAP0 : (A * P) 0 0 = x := by
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h0
  have hAP1 : (A * P) 1 0 = y := by
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using h1
  let B := Q * (A * P)
  have hBFirst : B 0 0 = 1 ∧ B 1 0 = 0 := by
    constructor
    · change (Q * (A * P)) 0 0 = 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, hAP0, hAP1]
      simp [Q]
      nlinarith [hBez]
    · change (Q * (A * P)) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hAP0, hAP1]
      simp [Q]
      ring
  have hBDet : B.det = -1 := by
    simp [B, Matrix.det_mul, hP, hQ, hDet]
  refine ⟨P, hP, B 0 1, ?_⟩
  rw [← integer_fixedFirst_reflection_normalform B hBFirst hBDet]
  change A * P = P * (Q * (A * P))
  rw [← Matrix.mul_assoc, hPQ, one_mul]

end

end Matrix
