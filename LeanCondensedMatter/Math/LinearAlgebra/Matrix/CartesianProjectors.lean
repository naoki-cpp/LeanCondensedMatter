import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

/-!
# Outer-product and transverse matrix numerators

For a vector `k` over any commutative ring with finite coordinate index, use Mathlib's rank-one
matrix `Matrix.vecMulVec k k` for the longitudinal numerator `k kᵀ` and define its transverse complement
`(k ⬝ᵥ k) I - k kᵀ`. Their squared-norm-scaled idempotence and mutual
annihilation follow without division by `k ⬝ᵥ k`, so the identities
also hold at `k = 0`.

These are elementary finite-dimensional matrix identities; no orbital
Hamiltonian, band interpretation, or physical momentum measure is assumed.
-/

namespace CartesianProjectors

open scoped Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- For a unit direction, the double commutator with its rank-one projector
reduces to the anticommutator on skew-symmetric matrices. -/
theorem outer_double_commutator [IsDomain R] [NeZero (2 : R)]
    (k : ι → R) (hk : k ⬝ᵥ k = 1) (X : Matrix ι ι R) (hX : Xᵀ = -X) :
    let P := Matrix.vecMulVec k k
    P * (P * X - X * P) - (P * X - X * P) * P = P * X + X * P := by
  intro P
  have hzero : k ⬝ᵥ X *ᵥ k = 0 := by
    have h := Matrix.dotProduct_transpose_mulVec X k k
    rw [hX, Matrix.neg_mulVec, dotProduct_neg] at h
    refine (mul_eq_zero.mp (show (2 : R) * (k ⬝ᵥ X *ᵥ k) = 0 from ?_)).resolve_left (NeZero.ne 2)
    rw [two_mul, ← sub_neg_eq_add, h, sub_self]
  have hP : P * P = P := by
    unfold P
    rw [Matrix.vecMulVec_mul_vecMulVec, hk, one_smul]
  have hPX : P * X * P = 0 := by
    unfold P
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
      hzero, zero_smul, Matrix.vecMulVec_zero]
  rw [mul_sub, sub_mul, ← mul_assoc P P X, ← mul_assoc P X P, mul_assoc X P P,
    hP, hPX, sub_zero, zero_sub, sub_neg_eq_add]

variable [DecidableEq ι]

/-- The unnormalized matrix transverse to `k`. -/
def transverse (k : ι → R) : Matrix ι ι R :=
  (k ⬝ᵥ k) • (1 : Matrix ι ι R) - Matrix.vecMulVec k k

theorem outer_add_transverse (k : ι → R) :
    Matrix.vecMulVec k k + transverse k = (k ⬝ᵥ k) • (1 : Matrix ι ι R) := by
  rw [transverse, add_comm (Matrix.vecMulVec k k), sub_add_cancel]

theorem outer_mul_transverse (k : ι → R) :
    Matrix.vecMulVec k k * transverse k = 0 := by
  simp [transverse, mul_sub, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem transverse_mul_outer (k : ι → R) :
    transverse k * Matrix.vecMulVec k k = 0 := by
  simp [transverse, sub_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

theorem transverse_mul_self (k : ι → R) :
    transverse k * transverse k = (k ⬝ᵥ k) • transverse k := by
  calc
    transverse k * transverse k = ((k ⬝ᵥ k) • 1 - Matrix.vecMulVec k k) * transverse k := rfl
    _ = _ := by simp [sub_mul, outer_mul_transverse]

end CartesianProjectors
