/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-dimensional Cayley–Hamilton identities

Cayley–Hamilton reduces the planar matrix powers to short degree-two polynomial identities.
A power identity supplies a multiple of the order, not necessarily the exact order.
-/

namespace Matrix

variable {R : Type*} [CommRing R] [Nontrivial R]

open Polynomial

/-- The planar rotation-compatible block with diagonal coefficient `c 0` and
oriented off-diagonal coefficient `c 1`. The coefficients need not form a unit vector. -/
def planarRotationBlock {S : Type*} [Neg S] (c : Fin 2 → S) : Matrix (Fin 2) (Fin 2) S :=
  !![c 0, -(c 1); c 1, c 0]

@[simp] theorem planarRotationBlock_apply_zero_zero {S : Type*} [Neg S] (c : Fin 2 → S) :
    planarRotationBlock c 0 0 = c 0 := rfl

@[simp] theorem planarRotationBlock_apply_zero_one {S : Type*} [Neg S] (c : Fin 2 → S) :
    planarRotationBlock c 0 1 = -(c 1) := rfl

@[simp] theorem planarRotationBlock_apply_one_zero {S : Type*} [Neg S] (c : Fin 2 → S) :
    planarRotationBlock c 1 0 = c 1 := rfl

@[simp] theorem planarRotationBlock_apply_one_one {S : Type*} [Neg S] (c : Fin 2 → S) :
    planarRotationBlock c 1 1 = c 0 := rfl

omit [Nontrivial R] in
/-- A quarter turn already forces the longitudinal/transverse decomposition.
The first column determines the response to every in-plane input. -/
theorem commute_quarterTurn_iff_planarRotationBlock (K : Matrix (Fin 2) (Fin 2) R) :
    K * planarRotationBlock ![0, 1] = planarRotationBlock ![0, 1] * K ↔
      K = planarRotationBlock (fun i => K i 0) := by
  constructor
  · intro h
    have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) h
    have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 1 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two, planarRotationBlock] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarRotationBlock, h0, h1]
  · intro h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, planarRotationBlock]

omit [Nontrivial R] in
@[simp] theorem planarRotationBlock_mulVec_zero (c v : Fin 2 → R) :
    (planarRotationBlock c).mulVec v 0 = c 0 * v 0 - c 1 * v 1 := by
  simp [planarRotationBlock, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

omit [Nontrivial R] in
@[simp] theorem planarRotationBlock_mulVec_one (c v : Fin 2 → R) :
    (planarRotationBlock c).mulVec v 1 = c 1 * v 0 + c 0 * v 1 := by
  simp [planarRotationBlock, mulVec, dotProduct, Fin.sum_univ_two]

omit [Nontrivial R] in
/-- Determinant of a planar rotation-compatible block; over a complex field
the two squares are algebraic squares, not absolute squares. -/
theorem det_planarRotationBlock (c : Fin 2 → R) :
    (planarRotationBlock c).det = (c 0)^2 + (c 1)^2 := by
  simp [det_fin_two, pow_two]

omit [Nontrivial R] in
/-- Subtracting a planar block from the identity preserves its form. -/
theorem one_sub_planarRotationBlock (c : Fin 2 → R) :
    1 - planarRotationBlock c = planarRotationBlock ![1 - c 0, -(c 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planarRotationBlock]

omit [Nontrivial R] in
/-- Determinant of the shifted planar block. -/
theorem det_one_sub_planarRotationBlock (c : Fin 2 → R) :
    (1 - planarRotationBlock c).det = (1 - c 0)^2 + (c 1)^2 := by
  simp [one_sub_planarRotationBlock, det_planarRotationBlock]

/-- First inverse column of a nonsingular planar block. -/
theorem inv_planarRotationBlock_mulVec_first {K : Type*} [Field K] (c : Fin 2 → K)
    (_hd : (planarRotationBlock c).det ≠ 0) :
    (planarRotationBlock c)⁻¹ *ᵥ ![1, 0] =
      ![c 0 / (planarRotationBlock c).det, -(c 1) / (planarRotationBlock c).det] := by
  rw [inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

/-- First inverse column of the identity minus a planar block. -/
theorem inv_one_sub_planarRotationBlock_mulVec_first {K : Type*} [Field K] (c : Fin 2 → K)
    (hd : (1 - planarRotationBlock c).det ≠ 0) :
    (1 - planarRotationBlock c)⁻¹ *ᵥ ![1, 0] =
      ![(1 - c 0) / (1 - planarRotationBlock c).det, c 1 / (1 - planarRotationBlock c).det] := by
  have hdBlock : (planarRotationBlock (![1 - c 0, -(c 1)] : Fin 2 → K)).det ≠ 0 := by
    rwa [← one_sub_planarRotationBlock c]
  have h := inv_planarRotationBlock_mulVec_first (![1 - c 0, -(c 1)] : Fin 2 → K) hdBlock
  rw [← one_sub_planarRotationBlock c] at h
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h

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

open Filter

/-- A planar block depends continuously on both coefficients. -/
theorem continuous_planarRotationBlock {S : Type*} [TopologicalSpace S] [Neg S]
    [ContinuousNeg S] : Continuous (Matrix.planarRotationBlock : (Fin 2 → S) → _) := by
  apply continuous_matrix
  simp only [Fin.forall_fin_two]
  exact ⟨⟨continuous_apply 0, (continuous_apply 1).neg⟩, ⟨continuous_apply 1, continuous_apply 0⟩⟩

/-- Joint convergence of a planar block and its input vector. -/
theorem tendsto_planarRotationBlock_mulVec
    {S : Type*} [Ring S] [TopologicalSpace S] [IsTopologicalRing S]
    {ι : Type*} {l : Filter ι} {rung coefficients : ι → (Fin 2 → S)}
    {rung₀ coefficients₀ : Fin 2 → S} (hrung : Tendsto rung l (nhds rung₀))
    (hcoefficients : Tendsto coefficients l (nhds coefficients₀)) :
    Tendsto (fun a => (planarRotationBlock (rung a)).mulVec (coefficients a)) l
      (nhds ((planarRotationBlock rung₀).mulVec coefficients₀)) := by
  have h : Continuous (fun x : (Fin 2 → S) × (Fin 2 → S) =>
      ((Matrix.planarRotationBlock x.1).mulVec x.2)) :=
    (continuous_planarRotationBlock.comp continuous_fst).matrix_mulVec continuous_snd
  have hpair : Tendsto (fun a => (rung a, coefficients a)) l
      (nhds (rung₀, coefficients₀)) := hrung.prodMk_nhds hcoefficients
  simpa only [Function.comp_def] using (h.tendsto (rung₀, coefficients₀)).comp hpair

/-- Convergence of planar coefficients propagates to the shifted determinant. -/
theorem tendsto_det_one_sub_planarRotationBlock
    {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    {ι : Type*} {l : Filter ι}
    {rung : ι → (Fin 2 → S)} {rung₀ : (Fin 2 → S)}
    (hrung : Tendsto rung l (nhds rung₀)) :
    Tendsto (fun a => (1 - Matrix.planarRotationBlock (rung a)).det) l
      (nhds ((1 - Matrix.planarRotationBlock rung₀).det)) := by
  have h : Continuous (fun c : Fin 2 → S => (1 - planarRotationBlock c).det) :=
    (continuous_const.sub continuous_planarRotationBlock).matrix_det
  simpa only [Function.comp_def] using (h.tendsto rung₀).comp hrung

end Matrix
