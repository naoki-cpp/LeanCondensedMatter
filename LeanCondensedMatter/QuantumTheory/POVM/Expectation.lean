import LeanCondensedMatter.Analysis.Operator.POVM.Moment
import LeanCondensedMatter.QuantumTheory.POVM.Born

/-!
# Expectations of finite measurements

The integral of a real measurement value against a finite Born distribution is a weighted sum.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace QuantumTheory

/-- The integral over the finite Born measure is its familiar weighted sum. -/
theorem measurementExpectation_eq_sum (P : POVM H M) (ρ : DensityOperator H)
    (f : M → ℝ) :
    measurementExpectation P ρ f = ∑ m, f m * (bornProbability P ρ {m} (measurableSet_singleton m) : ℝ) := by
  classical
  change (∫ m, f m ∂(bornMeasure P ρ)) = _
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, bornMeasure_apply P ρ _ (measurableSet_singleton _), smul_eq_mul, mul_comm]

end QuantumTheory
