import Mathlib.Analysis.Normed.Ring.InfiniteSum
import LeanCondensedMatter.QuantumTheory.POVM.Measure
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option linter.style.header false

/-!
# Discrete quantum measurements

Countable Born distributions and finite measurement means are specializations of the general Born measure.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap MeasureTheory
open scoped BigOperators ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]

section

variable [Countable M]

/-- The normalized countable Born distribution is the PMF of the discrete Born measure. -/
noncomputable def bornPMF (P : POVM H M) (ρ : DensityOperator H) : PMF M :=
  (bornMeasure P ρ).toPMF

/-- Evaluation of the Born probability mass function recovers the canonical nonnegative
probability, embedded in `ENNReal`. -/
@[simp]
theorem bornPMF_apply (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornPMF P ρ m = (bornProbability P ρ {m} (measurableSet_singleton m) : ENNReal) :=
  bornMeasure_apply P ρ {m} (measurableSet_singleton m)

/-- The canonical nonnegative Born probabilities have sum one. -/
theorem hasSum_bornProbability_singleton (P : POVM H M) (ρ : DensityOperator H) :
    HasSum (fun m : M => bornProbability P ρ {m} (measurableSet_singleton m)) 1 := by
  apply ENNReal.hasSum_coe.mp
  change HasSum (fun m : M => (bornProbability P ρ {m} (measurableSet_singleton m) : ENNReal)) (1 : ENNReal)
  exact HasSum.congr_fun (bornPMF P ρ).hasSum_coe_one fun m =>
    (bornPMF_apply P ρ m).symm

end

section

variable [Fintype M]

/-- The integral over the finite Born measure is its familiar weighted sum. -/
theorem measurementExpectation_eq_sum (P : POVM H M) (ρ : DensityOperator H)
    (f : M → ℝ) :
    measurementExpectation P ρ f Integrable.of_finite =
      ∑ m, f m * (bornProbability P ρ {m} (measurableSet_singleton m) : ℝ) := by
  classical
  change (∫ m, f m ∂(bornMeasure P ρ)) = _
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, bornMeasure_apply P ρ _ (measurableSet_singleton _), smul_eq_mul, mul_comm]

end

end QuantumTheory
