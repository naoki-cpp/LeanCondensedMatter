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

The discrete scalar measures use Dirac masses. The general density-measure construction
supplies normalization and trace evaluation; the PMF is recovered from singleton masses.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap MeasureTheory
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Countable M]

/-- Strong normalization implies diagonal weak-operator normalization. -/
theorem POVM.hasSum_inner_apply (P : POVM H M) (x : H) :
    HasSum (fun m => (inner ℂ x (P.E m x) : ℂ)) (inner ℂ x x) :=
  (innerSL ℂ x).hasSum (P.hasSum_apply x)

/-- The self-adjoint complex scalar `Tr(ρ Eₘ)` representing a Born probability. -/
noncomputable def probSelfAdjoint
    (P : POVM H M) (ρ : DensityOperator H) (m : M) : selfAdjoint ℂ :=
  ⟨ρ.expectation (P.E m),
    ρ.expectation_isSelfAdjoint_of_isSymmetric (P.pos m).isSelfAdjoint.isSymmetric⟩

/-- The canonical nonnegative Born probability. The real value is obtained losslessly from the
proved-self-adjoint complex expectation, and positivity of the effect supplies the nonnegativity
proof required by `NNReal`. -/
noncomputable def probNNReal (P : POVM H M) (ρ : DensityOperator H) (m : M) : NNReal :=
  NNReal.mk
    (Complex.selfAdjointEquiv (probSelfAdjoint P ρ m))
    (by
      unfold probSelfAdjoint Complex.selfAdjointEquiv
      exact ρ.expectation_re_nonneg_of_isPositive (P.pos m))

/-- The complex density-state expectation of a POVM effect is exactly the complex embedding of the
canonical nonnegative Born probability. -/
@[simp]
theorem DensityOperator.expectation_effect_eq_probNNReal
    (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    ρ.expectation (P.E m) = ((probNNReal P ρ m : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa [probNNReal, probSelfAdjoint, Complex.selfAdjointEquiv] using
      ρ.expectation_im_eq_zero_of_isSymmetric (P.pos m).isSelfAdjoint.isSymmetric

namespace POVM

variable [MeasurableSpace M]

/-- The scalar measure of a discrete POVM in a vector. -/
def vectorMeasure (P : POVM H M) (x : H) : Measure M :=
  Measure.sum fun m =>
    ENNReal.ofReal (diagonalExpectationValue (P.E m) (P.pos m).isSelfAdjoint x) • Measure.dirac m

/-- Unit vectors give normalized scalar measures. -/
theorem vectorMeasure_univ (P : POVM H M) (x : H) (hx : ‖x‖ = 1) :
    P.vectorMeasure x Set.univ = 1 := by
  have hcomplex : HasSum
      (fun m => (diagonalExpectationValue (P.E m) (P.pos m).isSelfAdjoint x : ℂ))
      ((1 : ℝ) : ℂ) := by
    simpa [coe_diagonalExpectationValue_right, inner_self_eq_norm_sq_to_K, hx] using
      P.hasSum_inner_apply x
  have hreal := Complex.hasSum_ofReal.mp hcomplex
  rw [vectorMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m => diagonalExpectationValue_nonneg (P.E m) (P.pos m) x) hreal.summable,
    hreal.tsum_eq]
  simp

/-- The Born measure of a discrete POVM uses the same density mixture as general POVMs. -/
def bornMeasure (P : POVM H M) (ρ : DensityOperator H) : Measure M :=
  densityMeasure ρ P.vectorMeasure

instance bornMeasure_isProbabilityMeasure (P : POVM H M) (ρ : DensityOperator H) :
    IsProbabilityMeasure (P.bornMeasure ρ) :=
  densityMeasure_isProbabilityMeasure ρ P.vectorMeasure P.vectorMeasure_univ

/-- Singleton masses recover the typed Born probabilities. -/
theorem bornMeasure_singleton (P : POVM H M) (ρ : DensityOperator H)
    [MeasurableSingletonClass M] (m : M) :
    P.bornMeasure ρ {m} = (probNNReal P ρ m : ENNReal) := by
  let A : Observable H := ⟨P.E m, (P.pos m).isSelfAdjoint⟩
  have h : ρ.observableExpectation A = (probNNReal P ρ m : ℝ) := by
    apply Complex.ofReal_injective
    exact (ρ.expectation_observable A).symm.trans (ρ.expectation_effect_eq_probNNReal P m)
  change densityMeasure ρ P.vectorMeasure {m} = _
  rw [densityMeasure_apply ρ P.vectorMeasure _ (measurableSet_singleton m) (P.E m) (P.pos m)
    (fun x => Measure.sum_smul_dirac_singleton)]
  change ENNReal.ofReal (ρ.observableExpectation A) = _
  rw [h]
  simp

end POVM

/-- The normalized countable Born distribution is the PMF of the discrete Born measure. -/
noncomputable def bornPMF (P : POVM H M) (ρ : DensityOperator H) : PMF M :=
  letI : MeasurableSpace M := ⊤
  letI : MeasurableSingletonClass M := ⟨fun _ => trivial⟩
  (P.bornMeasure ρ).toPMF

/-- Evaluation of the Born probability mass function recovers the canonical nonnegative
probability, embedded in `ENNReal`. -/
@[simp]
theorem bornPMF_apply (P : POVM H M) (ρ : DensityOperator H) (m : M) :
    bornPMF P ρ m = (probNNReal P ρ m : ENNReal) := by
  letI : MeasurableSpace M := ⊤
  letI : MeasurableSingletonClass M := ⟨fun _ => trivial⟩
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
