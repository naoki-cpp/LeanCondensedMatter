import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Gram matrices of operator expectations -/

namespace QuantumTheory

open scoped ComplexOrder

/-- The correlations of any family of bounded operators are positive semidefinite.
The quadratic form only involves a finitely supported linear combination. -/
theorem DensityOperator.posSemidef_expectation_star_mul
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : DensityOperator H) (X : ι → H →L[ℂ] H) :
    (Matrix.of fun i j => ρ.expectation (star (X i) * X j)).PosSemidef := by
  refine ⟨?_, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply, ← ρ.expectation_star, star_mul, star_star]
  intro x
  let T := ∑ i ∈ x.support, x i • X i
  have hp : 0 ≤ ρ.expectation (star T * T) :=
    ρ.expectation_nonneg_of_isPositive (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  dsimp only [T] at hp
  rw [star_sum, Finset.sum_mul] at hp
  refine hp.trans_eq ?_
  simp only [Finsupp.sum, Matrix.of_apply, Finset.mul_sum, star_smul, smul_mul_assoc,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

end QuantumTheory
