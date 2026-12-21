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

Cayley–Hamilton reduces the planar matrix powers to short degree-two polynomial identities.
A power identity supplies a multiple of the order, not necessarily the exact order.
-/

namespace Matrix

variable {R : Type*} [CommRing R] [Nontrivial R]

open Polynomial

/-- A determinant-one `2 × 2` matrix of trace zero has fourth power one. -/
theorem pow_four_eq_one_of_trace_zero_det_one (M : Matrix (Fin 2) (Fin 2) R)
    (htrace : M.trace = 0) (hdet : M.det = 1) : M ^ 4 = 1 := by
  have h : M ^ 2 = -1 := eq_neg_iff_add_eq_zero.mpr (by
    simpa [charpoly_fin_two, htrace, hdet] using M.aeval_self_charpoly)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]
  simp

/-- For a determinant-one matrix whose squared trace is one, the cube is the
scalar matrix with coefficient minus its trace. No orthogonality is required. -/
theorem cube_eq_neg_trace_smul_one_of_trace_sq_eq_one_det_one
    (M : Matrix (Fin 2) (Fin 2) R) (ht : M.trace ^ 2 = 1) (hd : M.det = 1) :
    M ^ 3 = -(M.trace • 1) := by
  apply eq_neg_iff_add_eq_zero.mpr
  have hp : X ^ 3 + C M.trace = (X + C M.trace) * M.charpoly := by
    rw [charpoly_fin_two, hd, map_one]
    calc
      _ = (X + C M.trace) * (X ^ 2 - C M.trace * X + 1) +
          (C M.trace ^ 2 - 1) * X := by ring
      _ = _ := by rw [← map_pow, ht, map_one, sub_self, zero_mul, add_zero]
  simpa only [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    map_mul, M.aeval_self_charpoly, mul_zero] using congrArg (aeval M) hp

omit [Nontrivial R] in
/-- A `2 × 2` matrix satisfying `M * Mᵀ = 1` and `det M = -1` has trace zero. -/
theorem trace_eq_zero_of_mul_transpose_eq_one_det_neg_one
    (M : Matrix (Fin 2) (Fin 2) R)
    (horth : M * Mᵀ = 1) (hdet : M.det = -1) : M.trace = 0 := by
  have hAdj : M.adjugate = -Mᵀ := by
    simpa [horth, Matrix.adjugate_mul, hdet] using (Matrix.mul_assoc M.adjugate M Mᵀ).symm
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
