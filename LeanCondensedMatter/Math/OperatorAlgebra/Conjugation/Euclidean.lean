import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Antiunitary
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option linter.style.header false

/-!
# Complex conjugation in the coordinate basis
-/

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The antiunitary fixing the real coordinate vectors. -/
noncomputable def coordinateConjugation (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ ι :=
  let e := lpPiLpₗᵢ (fun _ : ι => ℂ) ℂ (p := 2)
  (e.symm.trans (starₗᵢ ℂ)).trans e

/-- Conjugation of an operator is entrywise conjugation, without transposition. -/
theorem coordinateConjugation_toEuclideanCLM [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : ∀ i j, star (A i j) = B i j) :
    (coordinateConjugation ι).conjugateOperator ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) B := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  change star (∑ j, A i j * star (x j)) = ∑ j, B i j * x j
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul, star_star, h i j, mul_comm]

end EuclideanSpace
