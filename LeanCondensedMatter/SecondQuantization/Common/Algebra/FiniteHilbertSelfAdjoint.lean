import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option linter.style.header false

/-!
# Adjointness of finite-Hilbert operator transport

The canonical finite-Hilbert realization of an algebraic Fock operator is written in the
configuration basis. Its matrix in the corresponding orthonormal basis is exactly the algebraic
coordinate matrix `matrixCoeff A`. Consequently adjoints and self-adjointness of bounded
transported operators are equivalent to conjugate-transpose identities for those coefficients.

This module is model-independent representation infrastructure. In particular, hopping and current
models can establish self-adjointness by proving a coefficient identity without depending on the
thermal layer.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*} [Fintype Config]

/-- Adjointness after finite-Hilbert transport is exactly conjugate transposition of the algebraic
coordinate matrix. -/
theorem star_finiteHilbertOperator_eq_iff_matrixCoeff
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    star (finiteHilbertOperatorAlgEquiv A) = finiteHilbertOperatorAlgEquiv B ↔
      ∀ m n : Config, star (matrixCoeff A n m) = matrixCoeff B m n := by
  classical
  let b := (finiteHilbertOrthonormalBasis (Config := Config)).toBasis
  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.coe_inj,
    ← (LinearMap.toMatrix b b).injective.eq_iff,
    ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint, ← Matrix.ext_iff]
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply]
  change (∀ m n : Config, star (finiteHilbertOperatorAlgEquiv A (finiteHilbertBasisState m) n) =
    finiteHilbertOperatorAlgEquiv B (finiteHilbertBasisState n) m) ↔ _
  simp only [finiteHilbertOperator_basis_apply]

end
end Common
end SecondQuantization
