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

/-- The canonical nonnegative Born probability. The real value is obtained losslessly from the
proved-self-adjoint complex expectation, and positivity of the effect supplies the nonnegativity
proof required by `NNReal`. -/
noncomputable def probNNReal (P : POVM H M) (ρ : DensityOperator H) (m : M) : NNReal :=
  NNReal.mk
    (Complex.selfAdjointEquiv ⟨ρ.expectation (P.E m),
        ρ.expectation_isSelfAdjoint_of_isSymmetric (P.E_pos m).isSelfAdjoint.isSymmetric⟩)
    (by
      exact ρ.expectation_re_nonneg_of_isPositive (P.E_pos m))

/-- The complex density-state expectation of a POVM effect is exactly the complex embedding of the
canonical nonnegative Born probability. -/
@[simp]
theorem DensityOperator.expectation_effect_eq_probNNReal
    (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    ρ.expectation (P.E m) = ((probNNReal P ρ m : ℝ) : ℂ) :=
  (Complex.coe_selfAdjointEquiv
    ⟨ρ.expectation (P.E m), ρ.expectation_isSelfAdjoint_of_isSymmetric
      (P.E_pos m).isSelfAdjoint.isSymmetric⟩).symm

/-- Singleton masses recover the typed Born probabilities. -/
theorem _root_.POVM.bornMeasure_singleton (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    P.bornMeasure ρ {m} = (probNNReal P ρ m : ENNReal) := by
  calc
    _ = ENNReal.ofReal (Complex.selfAdjointEquiv ⟨ρ.expectation (P.E m),
        ρ.expectation_isSelfAdjoint_of_isSymmetric (P.E_pos m).isSelfAdjoint.isSymmetric⟩) :=
      P.bornMeasure_apply ρ {m} (measurableSet_singleton m)
    _ = _ := by
      change ENNReal.ofReal (probNNReal P ρ m : ℝ) = _
      exact ENNReal.ofReal_coe_nnreal

variable [Countable M]

/-- The normalized countable Born distribution is the PMF of the discrete Born measure. -/
noncomputable def bornPMF (P : POVM H M) (ρ : DensityOperator H) : PMF M :=
  (P.bornMeasure ρ).toPMF

/-- Evaluation of the Born probability mass function recovers the canonical nonnegative
probability, embedded in `ENNReal`. -/
@[simp]
theorem bornPMF_apply (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornPMF P ρ m = (probNNReal P ρ m : ENNReal) :=
  P.bornMeasure_singleton ρ m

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
