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
