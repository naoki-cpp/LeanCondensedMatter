import LeanCondensedMatter.LinearAlgebra.Finsupp.MatrixUnit
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

set_option linter.style.header false

/-!
# Diagonal endomorphisms of free modules

The pointwise function algebra acts coordinatewise on finitely supported
vectors. The index type need not be finite.
-/

namespace Finsupp

variable {R Config : Type*} [CommSemiring R]

/-- Pointwise scalar multiplication defines an algebra representation on a free module. -/
noncomputable def diagonalOperator :
    (Config → R) →ₐ[R] ((Config →₀ R) →ₗ[R] (Config →₀ R)) := by
  letI : SMulCommClass (Config → R) R (Config →₀ R) :=
    ⟨fun a r x => Finsupp.ext fun i => by
      change a i * (r * x i) = r * (a i * x i)
      exact mul_left_comm _ _ _⟩
  exact Algebra.lsmul R R (Config →₀ R)

/-- Diagonal endomorphisms multiply each coordinate by its specified scalar. -/
theorem diagonalOperator_apply (a : Config → R) (x : Config →₀ R) (c : Config) :
    diagonalOperator a x c = a c * x c :=
  rfl

@[simp]
theorem diagonalOperator_single (a : Config → R) (c : Config) :
    diagonalOperator a (Finsupp.single c 1) = a c • Finsupp.single c 1 := by
  classical
  ext i
  rw [diagonalOperator_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : i = c
  · subst i
    rfl
  · rw [Finsupp.single_eq_of_ne h, mul_zero, mul_zero]

/-- The representation recovers the scalar family from its action on basis vectors. -/
theorem diagonalOperator_injective :
    Function.Injective (diagonalOperator (R := R) (Config := Config)) := by
  intro a b h
  funext c
  have hc := congrArg (fun A : (Config →₀ R) →ₗ[R] (Config →₀ R) =>
    A (Finsupp.single c 1) c) h
  simpa [diagonalOperator_apply] using hc

/-- A diagonal endomorphism of a finite free module is the weighted sum of its
diagonal matrix units. -/
theorem diagonalOperator_eq_sum_matrixUnit [Fintype Config] (a : Config → R) :
    diagonalOperator a = ∑ i : Config, a i • matrixUnit i i := by
  classical
  apply LinearMap.ext
  intro v
  apply Finsupp.ext
  intro i
  simp [diagonalOperator_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, mul_ite]

end Finsupp
