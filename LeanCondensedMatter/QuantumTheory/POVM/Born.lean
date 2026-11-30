import Mathlib.Analysis.Normed.Ring.InfiniteSum
import LeanCondensedMatter.QuantumTheory.POVM.Measure
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option linter.style.header false

/-!
# Born probabilities for discrete POVMs

A Born probability is represented canonically as a nonnegative real number. The underlying complex
expectation is first proved self-adjoint and transported losslessly to `ℝ`; its nonnegativity then
bundles the value as `NNReal`. `bornPMF` packages all countable outcomes as a normalized probability
mass function.

The general POVM Born measure supplies normalization and trace evaluation; on a countable
space with measurable singletons the PMF is recovered from singleton masses.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap MeasureTheory
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]

/-- The probability of a singleton outcome. -/
abbrev probNNReal (P : POVM H M) (ρ : DensityOperator H) (m : M) : NNReal :=
  bornProbability P ρ {m} (measurableSet_singleton m)

/-- The complex density-state expectation of a POVM effect is exactly the complex embedding of the
canonical nonnegative Born probability. -/
@[simp]
theorem DensityOperator.expectation_effect_eq_probNNReal
    (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    ρ.expectation (P.E m) = ((probNNReal P ρ m : ℝ) : ℂ) :=
  (coe_bornProbability P ρ {m} (measurableSet_singleton m)).symm

/-- Singleton masses recover the typed Born probabilities. -/
theorem bornMeasure_singleton (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornMeasure P ρ {m} = (probNNReal P ρ m : ENNReal) :=
  bornMeasure_apply P ρ {m} (measurableSet_singleton m)

variable [Countable M]

/-- The normalized countable Born distribution is the PMF of the discrete Born measure. -/
noncomputable def bornPMF (P : POVM H M) (ρ : DensityOperator H) : PMF M :=
  (bornMeasure P ρ).toPMF

/-- Evaluation of the Born probability mass function recovers the canonical nonnegative
probability, embedded in `ENNReal`. -/
@[simp]
theorem bornPMF_apply (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornPMF P ρ m = (probNNReal P ρ m : ENNReal) :=
  bornMeasure_singleton P ρ m

/-- The canonical nonnegative Born probabilities have sum one. -/
theorem hasSum_probNNReal (P : POVM H M) (ρ : DensityOperator H) :
    HasSum (probNNReal P ρ) 1 := by
  apply ENNReal.hasSum_coe.mp
  change HasSum (fun m : M => (probNNReal P ρ m : ENNReal)) (1 : ENNReal)
  exact HasSum.congr_fun (bornPMF P ρ).hasSum_coe_one fun m =>
    (bornPMF_apply P ρ m).symm

/-- Every canonical discrete Born probability is at most one. -/
theorem probNNReal_le_one (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    probNNReal P ρ m ≤ 1 := by
  have h : (probNNReal P ρ m : ENNReal) ≤ 1 := by
    simpa using PMF.coe_le_one (bornPMF P ρ) m
  exact_mod_cast h

end QuantumTheory
