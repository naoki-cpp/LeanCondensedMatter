module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module

public section

/-!
# Lossless diagonal expectations

For a self-adjoint operator, a diagonal matrix element is a real scalar. This module packages that
fact before transporting the scalar to `ℝ`, so propositions and implementations do not silently
discard an imaginary part with `.re`.
-/

noncomputable section

/-- In a supplied finite orthonormal eigenbasis, the quadratic form of a diagonal operator
is the sum of its eigenvalues weighted by squared coordinates. The eigenvalues can be complex;
neither self-adjointness nor normalization of the vector is required. -/
theorem OrthonormalBasis.inner_map_eq_sum_of_diagonal
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H) (T : H →ₗ[ℂ] H) (d : ι → ℂ)
    (hd : ∀ i, T (b i) = d i • b i) (x : H) :
    inner ℂ x (T x) = ∑ i, d i * ((‖inner ℂ (b i) x‖ ^ 2 : ℝ) : ℂ) := by
  have hx : T x = ∑ i, inner ℂ (b i) x • (d i • b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, hd]
  rw [hx, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, mul_left_comm, ← inner_conj_symm x (b i),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

namespace ContinuousLinearMap

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal matrix element of a self-adjoint operator, bundled with its self-adjointness as a
complex scalar. -/
private noncomputable def diagonalExpectationSelfAdjoint
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) : selfAdjoint ℂ :=
  ⟨inner ℂ (T x) x, by
    change IsSelfAdjoint (inner ℂ (T x) x)
    have hsym : (T : H →ₗ[ℂ] H).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
    exact ((LinearMap.isSymmetric_iff_inner_map_self_real (T : H →ₗ[ℂ] H)).mp hsym x)⟩

/-- The real value of a self-adjoint diagonal matrix element, obtained losslessly through
`Complex.selfAdjointEquiv`. -/
noncomputable def diagonalExpectationValue
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) : ℝ :=
  Complex.selfAdjointEquiv (diagonalExpectationSelfAdjoint T hT x)

/-- Transporting a self-adjoint diagonal expectation to `ℝ` and back to `ℂ` recovers the original
matrix element exactly. -/
theorem coe_diagonalExpectationValue
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    (diagonalExpectationValue T hT x : ℂ) = inner ℂ (T x) x := by
  exact Complex.coe_selfAdjointEquiv (diagonalExpectationSelfAdjoint T hT x)

/-- The same lossless coercion identity in the physicists' inner-product orientation. -/
@[simp]
theorem coe_diagonalExpectationValue_right
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    (diagonalExpectationValue T hT x : ℂ) = inner ℂ x (T x) := by
  have hsym : (T : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  calc
    (diagonalExpectationValue T hT x : ℂ) = inner ℂ (T x) x :=
      coe_diagonalExpectationValue T hT x
    _ = inner ℂ x (T x) := hsym x x

/-- The lossless diagonal expectation in a unit eigenvector is its eigenvalue. -/
theorem diagonalExpectationValue_of_apply_eq_smul
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {x : H} {a : ℝ}
    (hTx : T x = (a : ℂ) • x) (hx : ‖x‖ = 1) :
    diagonalExpectationValue T hT x = a := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right, hTx, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp

/-- The lossless diagonal expectation of the zero operator vanishes. -/
theorem diagonalExpectationValue_zero
    (h0 : IsSelfAdjoint (0 : H →L[ℂ] H)) (x : H) :
    diagonalExpectationValue 0 h0 x = 0 := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right]
  simp

/-- A positive operator has a nonnegative lossless diagonal expectation. -/
theorem diagonalExpectationValue_nonneg
    (T : H →L[ℂ] H) (hT : T.IsPositive) (x : H) :
    0 ≤ diagonalExpectationValue T hT.isSelfAdjoint x := by
  have hcomplex : (0 : ℂ) ≤ inner ℂ x (T x) := hT.inner_nonneg_right x
  rw [← coe_diagonalExpectationValue_right T hT.isSelfAdjoint x] at hcomplex
  exact_mod_cast hcomplex

/-- The diagonal expectation of a positive operator, with nonnegativity carried in the codomain. -/
noncomputable abbrev diagonalExpectationNNReal
    (T : H →L[ℂ] H) (hT : T.IsPositive) (x : H) : NNReal :=
  NNReal.mk (diagonalExpectationValue T hT.isSelfAdjoint x)
    (diagonalExpectationValue_nonneg T hT x)

/-- Lossless diagonal expectation is additive in the operator. -/
@[simp]
theorem diagonalExpectationValue_add
    (T S : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hS : IsSelfAdjoint S) (x : H) :
    diagonalExpectationValue (T + S) (hT.add hS) x =
      diagonalExpectationValue T hT x + diagonalExpectationValue S hS x := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right, Complex.ofReal_add,
    coe_diagonalExpectationValue_right, coe_diagonalExpectationValue_right]
  simp [inner_add_right]

end ContinuousLinearMap
