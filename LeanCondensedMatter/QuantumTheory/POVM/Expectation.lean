import LeanCondensedMatter.QuantumTheory.POVM.PVM
import LeanCondensedMatter.QuantumTheory.POVM.Born

/-!
# Expectations of finite measurements

A real measurement value is averaged against the Born distribution. For finite outcomes, its
first-moment operator is self-adjoint and the probabilistic mean equals the density-state trace
functional evaluated on that operator. The Hilbert space need not be finite-dimensional.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace POVM

/-- The integral over the finite Born measure is its familiar weighted sum. -/
theorem measurementExpectation_eq_sum (P : POVM H M) (ρ : DensityOperator H)
    (f : M → ℝ) :
    P.measurementExpectation ρ f = ∑ m, f m * (probNNReal P ρ m : ℝ) := by
  classical
  change (∫ m, f m ∂P.bornMeasure ρ) = _
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, P.bornMeasure_singleton, smul_eq_mul, mul_comm]

/-- The first moment of a real-valued finite measurement is a bounded observable. -/
def firstMoment (P : POVM H M) (f : M → ℝ) : Observable H :=
  ⟨∑ m, (f m : ℂ) • P.E m, by
    rw [isSelfAdjoint_iff, star_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [star_smul, (P.E_pos m).isSelfAdjoint.star_eq]
    simp⟩

/-- The finite weighted effect sum represents the general scalar integral. -/
theorem firstMoment_represents (P : POVM H M) (f : M → ℝ) :
    P.RepresentsFirstMoment f (P.firstMoment f) := by
  classical
  intro x
  refine ⟨Integrable.of_finite, ?_⟩
  apply Complex.ofReal_injective
  rw [integral_fintype Integrable.of_finite, coe_diagonalExpectationValue_right]
  simp only [smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, firstMoment,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro m _
  rw [P.vectorMeasure_real_apply x {m} (measurableSet_singleton m),
    coe_diagonalExpectationValue_right, mul_comm]

end POVM

namespace PVM

/-- Each finite PVM projection lies in the corresponding eigenspace of the first moment. -/
theorem firstMoment_mul_effect (P : PVM H M) (f : M → ℝ) (m : M) :
    (P.toPOVM.firstMoment f).1 * P.toPOVM.E m = (f m : ℂ) • P.toPOVM.E m := by
  classical
  rw [POVM.firstMoment, Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · rw [P.idempotent m]
  · intro n _ hn
    rw [P.orthogonal n m hn, smul_zero]

end PVM

end QuantumTheory
