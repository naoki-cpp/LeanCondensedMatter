/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Two-dimensional Cayley–Hamilton identities

The characteristic polynomial of a two-by-two matrix gives a quadratic identity.
If the characteristic polynomial divides `X ^ k - 1`, Cayley–Hamilton gives
the corresponding power identity. The degree-two cases specialize this criterion.
-/

namespace Matrix

variable {R : Type*} [CommRing R] [Nontrivial R]

open Polynomial

omit [Nontrivial R] in
/-- A characteristic polynomial dividing `X ^ k - 1` gives a power identity by
Cayley–Hamilton. The exponent is not necessarily the exact order. -/
private theorem pow_eq_one_of_charpoly_dvd_X_pow_sub_one
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (k : ℕ)
    (h : M.charpoly ∣ X ^ k - 1) : M ^ k = 1 := by
  obtain ⟨p, hp⟩ := h
  apply sub_eq_zero.mp
  simpa only [map_sub, map_pow, aeval_X, map_one, map_mul, M.aeval_self_charpoly, zero_mul]
    using congrArg (aeval M) hp

/-- A `2 × 2` matrix over a nontrivial commutative ring with determinant one and trace zero has fourth power one. -/
theorem pow_four_eq_one_of_trace_zero_det_one (M : Matrix (Fin 2) (Fin 2) R)
    (htrace : M.trace = 0) (hdet : M.det = 1) : M ^ 4 = 1 := by
  refine M.pow_eq_one_of_charpoly_dvd_X_pow_sub_one 4 ⟨X ^ 2 - 1, ?_⟩
  rw [charpoly_fin_two, htrace, hdet, map_zero, map_one, zero_mul, sub_zero]
  ring

/-- A determinant-one `2 × 2` matrix over a commutative ring with trace `-1` has cube one. -/
theorem pow_three_eq_one_of_trace_neg_one_det_one (M : Matrix (Fin 2) (Fin 2) R)
    (htrace : M.trace = -1) (hdet : M.det = 1) : M ^ 3 = 1 := by
  refine M.pow_eq_one_of_charpoly_dvd_X_pow_sub_one 3 ⟨X - 1, ?_⟩
  rw [charpoly_fin_two, htrace, hdet, map_neg, map_one]
  ring

/-- A determinant-one `2 × 2` matrix over a commutative ring with trace `1` has sixth power one. -/
theorem pow_six_eq_one_of_trace_one_det_one (M : Matrix (Fin 2) (Fin 2) R)
    (htrace : M.trace = 1) (hdet : M.det = 1) : M ^ 6 = 1 := by
  refine M.pow_eq_one_of_charpoly_dvd_X_pow_sub_one 6 ⟨(X + 1) * (X ^ 3 - 1), ?_⟩
  rw [charpoly_fin_two, htrace, hdet, map_one]
  ring

omit [Nontrivial R] in
/-- A `2 × 2` matrix satisfying `M * Mᵀ = 1` and `det M = -1` has trace zero. -/
theorem trace_eq_zero_of_mul_transpose_eq_one_det_neg_one
    (M : Matrix (Fin 2) (Fin 2) R)
    (horth : M * Mᵀ = 1) (hdet : M.det = -1) : M.trace = 0 := by
  have hAdj : M.adjugate = -Mᵀ := by
    calc
      M.adjugate = M.adjugate * (M * Mᵀ) := by rw [horth, mul_one]
      _ = -Mᵀ := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet]
        simp
  have hd : M 1 1 = -M 0 0 := by
    simpa [Matrix.adjugate_fin_two] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 0) hAdj
  rw [Matrix.trace_fin_two, hd, add_neg_cancel]

/-- A two-by-two matrix with zero trace and determinant minus one is an involution. -/
theorem sq_eq_one_of_trace_zero_det_neg_one (M : Matrix (Fin 2) (Fin 2) R)
    (htrace : M.trace = 0) (hdet : M.det = -1) : M ^ 2 = 1 := by
  simpa [Matrix.charpoly_fin_two, htrace, hdet, add_neg_eq_zero] using
    M.aeval_self_charpoly

/-- A transpose-orthogonal `2 × 2` matrix with determinant `-1` is an involution. -/
theorem sq_eq_one_of_mul_transpose_eq_one_det_neg_one
    (M : Matrix (Fin 2) (Fin 2) R)
    (horth : M * Mᵀ = 1) (hdet : M.det = -1) : M ^ 2 = 1 :=
  M.sq_eq_one_of_trace_zero_det_neg_one
    (M.trace_eq_zero_of_mul_transpose_eq_one_det_neg_one horth hdet) hdet

end Matrix
