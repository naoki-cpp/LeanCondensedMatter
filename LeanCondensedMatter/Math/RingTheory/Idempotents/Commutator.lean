import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

set_option linter.style.header false

/-! # Resolving an idempotent commutator

The four blocks of an operator relative to an idempotent and its complement
give diagonal action of the commutator with eigenvalues 0, +1 and −1.
No orthogonality, norm or geometric series is required.
-/

namespace Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Exact and unique solution of the shifted commutator equation
for a scaled idempotent. The two intersector coefficients have opposite
shifts, while the two intrasector blocks retain the unshifted denominator. -/
theorem solve_smul_sub_commutator_of_idempotent
    (P X : A) (hP : P * P = P) (ω δ : K)
    (hω : ω ≠ 0) (hm : ω - δ ≠ 0) (hp : ω + δ ≠ 0) :
    let Q := 1 - P
    let Y := ω⁻¹ • (P * X * P + Q * X * Q) +
      (ω - δ)⁻¹ • (P * X * Q) + (ω + δ)⁻¹ • (Q * X * P)
    ω • Y - δ • (P * Y - Y * P) = X ∧
      ∀ Z : A, ω • Z - δ • (P * Z - Z * P) = X → Z = Y := by
  let Q := 1 - P
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP]
  have split (B : A) : P * B * P + Q * B * Q + P * B * Q + Q * B * P = B := by
    dsimp [Q]
    noncomm_ring
  have eval (Z : A) : (P * (ω • Z - δ • (P * Z - Z * P)) * P =
        ω • (P * Z * P)) ∧
      (Q * (ω • Z - δ • (P * Z - Z * P)) * Q = ω • (Q * Z * Q)) ∧
      (P * (ω • Z - δ • (P * Z - Z * P)) * Q = (ω - δ) • (P * Z * Q)) ∧
      (Q * (ω • Z - δ • (P * Z - Z * P)) * P = (ω + δ) • (Q * Z * P)) := by
    have project (L R : A) :
        L * (ω • Z - δ • (P * Z - Z * P)) * R =
          ω • (L * Z * R) - δ • (((L * P) * Z) * R - (L * Z) * (P * R)) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc L P Z, ← mul_assoc L Z P, mul_assoc (L * Z) P R]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [project, hP, sub_self, smul_zero, sub_zero]
    · rw [project, hQP, hPQ, zero_mul, zero_mul, mul_zero, sub_self, smul_zero, sub_zero]
    · rw [project, hP, hPQ, mul_zero, sub_zero, sub_smul]
    · rw [project, hQP, hP, zero_mul, zero_mul, zero_sub, smul_neg, sub_neg_eq_add, add_smul]
  have lPP : P * (P * X * P) = P * X * P := by rw [← mul_assoc, ← mul_assoc, hP]
  have rPP : (P * X * P) * P = P * X * P := by rw [mul_assoc (P * X), hP]
  have lQQ : P * (Q * X * Q) = 0 := by simp [← mul_assoc, hPQ]
  have rQQ : (Q * X * Q) * P = 0 := by simp [mul_assoc, hQP]
  have lPQ : P * (P * X * Q) = P * X * Q := by rw [← mul_assoc, ← mul_assoc, hP]
  have rPQ : (P * X * Q) * P = 0 := by simp [mul_assoc, hQP]
  have lQP : P * (Q * X * P) = 0 := by simp [← mul_assoc, hPQ]
  have rQP : (Q * X * P) * P = Q * X * P := by rw [mul_assoc (Q * X), hP]
  let Y := ω⁻¹ • (P * X * P + Q * X * Q) +
    (ω - δ)⁻¹ • (P * X * Q) + (ω + δ)⁻¹ • (Q * X * P)
  change ω • Y - δ • (P * Y - Y * P) = X ∧
    ∀ Z : A, ω • Z - δ • (P * Z - Z * P) = X → Z = Y
  dsimp only [Y]
  constructor
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, lPP, rPP,
      lQQ, rQQ, lPQ, rPQ, lQP, rQP, add_zero, smul_zero]
    have h₀ : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
    have h₁ : ω * (ω - δ)⁻¹ - δ * (ω - δ)⁻¹ = 1 := by
      rw [← sub_mul, mul_inv_cancel₀ hm]
    have h₂ : ω * (ω + δ)⁻¹ + δ * (ω + δ)⁻¹ = 1 := by
      rw [← add_mul, mul_inv_cancel₀ hp]
    calc
      _ = (ω * ω⁻¹) • (P * X * P + Q * X * Q) +
          (ω * (ω - δ)⁻¹ - δ * (ω - δ)⁻¹) • (P * X * Q) +
          (ω * (ω + δ)⁻¹ + δ * (ω + δ)⁻¹) • (Q * X * P) := by
        simp only [smul_add, smul_sub, add_smul, sub_smul, ← smul_smul]
        abel
      _ = X := by simpa only [h₀, h₁, h₂, one_smul] using split X
  · intro Z h
    obtain ⟨hPP, hQQ, hPQ', hQP'⟩ := eval Z
    rw [h] at hPP hQQ hPQ' hQP'
    have reassemble := split Z
    rw [eq_inv_smul_iff₀ hω |>.2 hPP.symm, eq_inv_smul_iff₀ hω |>.2 hQQ.symm,
      eq_inv_smul_iff₀ hm |>.2 hPQ'.symm, eq_inv_smul_iff₀ hp |>.2 hQP'.symm] at reassemble
    rw [smul_add]
    exact reassemble.symm

end Algebra
