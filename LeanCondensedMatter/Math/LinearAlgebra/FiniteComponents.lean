module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.BilinearMap

public section

set_option linter.style.header false

/-!
# Finite-component module endomorphisms

Scalar matrices act on the finite index of module-valued families. Their
action is linear in the matrix and commutes with a common componentwise
endomorphism. No topology or function-space structure is required.
-/

namespace FiniteComponents

noncomputable section

variable {K M ι : Type*}

variable [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- Componentwise application, bundled as a linear map in the endomorphism. -/
@[expose] def componentwiseLinear (ι : Type*) :
    (M →ₗ[K] M) →ₗ[K] ((ι → M) →ₗ[K] (ι → M)) where
  toFun A := A.compLeft ι
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

variable [Fintype ι]

/-- A scalar matrix acting on the internal index of module-valued states, linear in both arguments. -/
@[expose] def internalOperatorLinear :
    Matrix ι ι K →ₗ[K] ((ι → M) →ₗ[K] (ι → M)) :=
  LinearMap.mk₂ K (fun S ψ a => ∑ b, S a b • ψ b)
    (fun _ _ _ => funext fun _ => by simp [add_smul, Finset.sum_add_distrib])
    (fun _ _ _ => funext fun _ => by simp [Finset.smul_sum, smul_smul])
    (fun _ _ _ => funext fun _ => by simp [smul_add, Finset.sum_add_distrib])
    (fun _ _ _ => funext fun _ => by simp [Finset.smul_sum, smul_smul, mul_comm])

@[simp]
theorem internalOperatorLinear_apply (S : Matrix ι ι K) (ψ : ι → M) (a : ι) :
    internalOperatorLinear S ψ a = ∑ b, S a b • ψ b := rfl

/-- A common componentwise endomorphism commutes with the internal matrix action. -/
theorem compLeft_commute_internalOperatorLinear (A : M →ₗ[K] M) (S : Matrix ι ι K) :
    Commute (A.compLeft ι) (internalOperatorLinear (M := M) S) := by
  apply LinearMap.ext
  intro ψ
  funext a
  change A (∑ b, S a b • ψ b) = ∑ b, S a b • A (ψ b)
  simp

end

end FiniteComponents
