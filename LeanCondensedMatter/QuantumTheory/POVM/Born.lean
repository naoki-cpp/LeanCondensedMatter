import Mathlib.Analysis.Normed.Ring.InfiniteSum
import LeanCondensedMatter.QuantumTheory.POVM.Measure
import LeanCondensedMatter.QuantumTheory.POVM.Basic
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
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]

/-- The diagonal singleton effects sum to the norm squared, by countable additivity. -/
theorem POVM.hasSum_inner_apply (P : POVM H M) (x : H) :
    HasSum (fun m => (inner ℂ x (P.E m x) : ℂ)) (inner ℂ x x) := by
  let μ := P.vectorMeasure x
  have hu : (∑' m : M, μ {m}) = μ Set.univ := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hfin : (∑' m : M, μ {m}) ≠ ∞ := hu.trans_ne (measure_ne_top μ _)
  have hr := ENNReal.hasSum_toReal hfin
  have hm : μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := P.vectorMeasure_univ x
  rw [← ENNReal.tsum_toReal_eq (fun m => measure_ne_top μ {m}), hu,
    hm, ENNReal.toReal_ofReal (by positivity)] at hr
  have hc := Complex.hasSum_ofReal.mpr hr
  have hnorm : Complex.ofReal (‖x‖ ^ 2) = inner ℂ x x := by
    simpa only [Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  rw [hnorm] at hc
  apply HasSum.congr_fun hc
  intro m
  rw [show μ {m} = ENNReal.ofReal
    (diagonalExpectationValue (P.E m) (P.E_pos m).isSelfAdjoint x) from
      P.vectorMeasure_apply x {m} (measurableSet_singleton m),
    ENNReal.toReal_ofReal (diagonalExpectationValue_nonneg _ (P.E_pos m) x),
    coe_diagonalExpectationValue_right]

/-- The self-adjoint complex scalar `Tr(ρ Eₘ)` representing a Born probability. -/
noncomputable def probSelfAdjoint
    (P : POVM H M) (ρ : DensityOperator H) (m : M) : selfAdjoint ℂ :=
  ρ.observableExpectationSelfAdjoint ⟨P.E m, (P.E_pos m).isSelfAdjoint⟩

/-- The canonical nonnegative Born probability. The real value is obtained losslessly from the
proved-self-adjoint complex expectation, and positivity of the effect supplies the nonnegativity
proof required by `NNReal`. -/
noncomputable def probNNReal (P : POVM H M) (ρ : DensityOperator H) (m : M) : NNReal :=
  NNReal.mk
    (Complex.selfAdjointEquiv (probSelfAdjoint P ρ m))
    (by
      unfold probSelfAdjoint DensityOperator.observableExpectationSelfAdjoint Complex.selfAdjointEquiv
      exact ρ.expectation_re_nonneg_of_isPositive (P.E_pos m))

/-- The complex density-state expectation of a POVM effect is exactly the complex embedding of the
canonical nonnegative Born probability. -/
@[simp]
theorem DensityOperator.expectation_effect_eq_probNNReal
    (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    ρ.expectation (P.E m) = ((probNNReal P ρ m : ℝ) : ℂ) :=
  ρ.expectation_observable ⟨P.E m, (P.E_pos m).isSelfAdjoint⟩

namespace POVM

/-- Singleton masses recover the typed Born probabilities. -/
theorem bornMeasure_singleton (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    P.bornMeasure ρ {m} = (probNNReal P ρ m : ENNReal) := by
  calc
    _ = ENNReal.ofReal (ρ.observableExpectation ⟨P.E m, (P.E_pos m).isSelfAdjoint⟩) :=
      P.bornMeasure_apply ρ {m} (measurableSet_singleton m)
    _ = _ := by
      change ENNReal.ofReal (probNNReal P ρ m : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal

end POVM

/-- The normalized countable Born distribution is the PMF of the discrete Born measure. -/
noncomputable def bornPMF (P : POVM H M) (ρ : DensityOperator H) : PMF M :=
  (P.bornMeasure ρ).toPMF

/-- Evaluation of the Born probability mass function recovers the canonical nonnegative
probability, embedded in `ENNReal`. -/
@[simp]
theorem bornPMF_apply (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornPMF P ρ m = (probNNReal P ρ m : ENNReal) := by
  exact P.bornMeasure_singleton ρ m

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
