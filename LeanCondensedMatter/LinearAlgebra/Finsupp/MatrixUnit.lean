import Mathlib.LinearAlgebra.Finsupp.VectorSpace

set_option linter.style.header false

/-!
# Matrix units of free modules

Coordinate insertion composed with coordinate evaluation gives matrix units even
for infinite index types. On a finite index type they reconstruct every endomorphism.
-/

namespace Finsupp

variable {R ι : Type*} [CommSemiring R]

/-- Send the coordinate at `j` to the coordinate at `i`, annihilating the others. -/
noncomputable def matrixUnit (i j : ι) : (ι →₀ R) →ₗ[R] (ι →₀ R) :=
  (Finsupp.lsingle i).comp (Finsupp.lapply j)

@[simp]
theorem matrixUnit_apply (i j : ι) (v : ι →₀ R) :
    matrixUnit i j v = Finsupp.single i (v j) :=
  rfl

/-- Every endomorphism of a finite free module is the sum of its matrix units
weighted by its coordinate entries. -/
theorem eq_sum_matrixUnit [Fintype ι] (A : (ι →₀ R) →ₗ[R] (ι →₀ R)) :
    A = ∑ i : ι, ∑ j : ι, A (Finsupp.single j 1) i • matrixUnit i j := by
  classical
  apply Finsupp.basisSingleOne.ext
  intro j
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp [LinearMap.sum_apply, Finsupp.finsetSum_apply, matrixUnit_apply,
    Finsupp.single_apply]

end Finsupp
