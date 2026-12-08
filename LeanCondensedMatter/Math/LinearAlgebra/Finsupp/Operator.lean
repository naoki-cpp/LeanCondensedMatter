import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Finsupp.Pointwise

set_option linter.style.header false

/-!
# Coordinate endomorphisms of free modules

Matrix units are coordinate insertion composed with coordinate evaluation; diagonal
endomorphisms act by pointwise multiplication. Both constructions apply to arbitrary
index types, with finite-index expansions where available.
-/

namespace Finsupp

variable {R ι : Type*} [CommSemiring R]

/-- Send the coordinate at `j` to the coordinate at `i`, annihilating the others. -/
noncomputable abbrev matrixUnit (i j : ι) : (ι →₀ R) →ₗ[R] (ι →₀ R) :=
  (Finsupp.lsingle i).comp (Finsupp.lapply j)

/-- Every endomorphism of a finite free module is the sum of its matrix units
weighted by its coordinate entries. -/
theorem eq_sum_matrixUnit [Fintype ι] (A : (ι →₀ R) →ₗ[R] (ι →₀ R)) :
    A = ∑ i : ι, ∑ j : ι, A (Finsupp.single j 1) i • matrixUnit i j := by
  classical
  apply Finsupp.basisSingleOne.ext
  intro j
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp [LinearMap.sum_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply]


/-- Covariance of a linear realization of coordinate endomorphisms follows from
the matrix-unit transformation law and the corresponding entry transformation.
The target may be any module; no multiplicativity of either map is required. -/
theorem map_endomorphism_of_matrixUnit_relabel [Finite ι]
    {V : Type*} [AddCommMonoid V] [Module R V]
    (D : ((ι →₀ R) →ₗ[R] (ι →₀ R)) →ₗ[R] V) (Φ : V →ₗ[R] V)
    (p : Equiv.Perm ι) (A B : (ι →₀ R) →ₗ[R] (ι →₀ R))
    (hUnit : ∀ i j, Φ (D (matrixUnit i j)) = D (matrixUnit (p i) (p j)))
    (hentry : ∀ i j, B (Finsupp.single (p j) 1) (p i) = A (Finsupp.single j 1) i) :
    Φ (D A) = D B := by
  letI := Fintype.ofFinite ι
  rw [eq_sum_matrixUnit A, eq_sum_matrixUnit B]
  simp only [map_sum, map_smul, hUnit]
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  refine Fintype.sum_equiv p _ _ ?_
  intro j
  rw [hentry i j]

end Finsupp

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

section CommRing

variable {S ι : Type*} [CommRing S]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the coordinate basis, the commutator with a diagonal endomorphism is
entrywise multiplication by the difference of the diagonal coefficients.
No finiteness or locality hypothesis on the endomorphism is needed. -/
theorem lie_diagonalOperator_single_apply
    (A : (ι →₀ S) →ₗ[S] (ι →₀ S)) (d : ι → S) (i j : ι) :
    ⁅A, diagonalOperator d⁆ (Finsupp.single j 1) i =
      (d j - d i) * A (Finsupp.single j 1) i := by
  change (A (diagonalOperator d (Finsupp.single j 1)) -
    diagonalOperator d (A (Finsupp.single j 1))) i = _
  rw [Finsupp.sub_apply, diagonalOperator_single, map_smul, Finsupp.smul_apply,
    diagonalOperator_apply, smul_eq_mul, sub_mul]

end CommRing

end Finsupp
