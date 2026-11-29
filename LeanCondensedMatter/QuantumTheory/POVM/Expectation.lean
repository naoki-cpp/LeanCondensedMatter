import LeanCondensedMatter.QuantumTheory.POVM.DiscreteMeasure
import LeanCondensedMatter.QuantumTheory.POVM.Born

/-!
# Expectations of finite measurements

A real measurement value is averaged against the Born distribution. For finite outcomes, its
first-moment operator is self-adjoint and the probabilistic mean equals the density-state trace
functional evaluated on that operator. The Hilbert space need not be finite-dimensional.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory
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

/-- The probabilistic mean is exactly the complex trace functional of the first moment. -/
theorem expectation_firstMoment (P : POVM H M) (ρ : DensityOperator H) (f : M → ℝ) :
    ρ.expectation (P.firstMoment f).1 = (P.measurementExpectation ρ f : ℂ) := by
  classical
  simp only [firstMoment, map_sum, map_smul, smul_eq_mul,
    DensityOperator.expectation_effect_eq_probNNReal]
  rw [measurementExpectation_eq_sum]
  push_cast
  rfl

/-- The measurement mean agrees with the real observable expectation of the first moment. -/
theorem finiteMeasurementExpectation_eq_observableExpectation
    (P : POVM H M) (ρ : DensityOperator H) (f : M → ℝ) :
    P.measurementExpectation ρ f = ρ.observableExpectation (P.firstMoment f) := by
  apply Complex.ofReal_injective
  rw [← ρ.expectation_observable (P.firstMoment f)]
  exact (P.expectation_firstMoment ρ f).symm

/-- In a pure state, the probabilistic mean is the first moment's diagonal matrix element. -/
theorem measurementExpectation_pure (P : POVM H M) (ψ : StateVector H) (f : M → ℝ) :
    (P.measurementExpectation (pure ψ) f : ℂ) =
      inner ℂ ψ.1 ((P.firstMoment f).1 ψ.1) := by
  rw [← P.expectation_firstMoment (pure ψ) f]
  exact DensityOperator.expectation_pure ψ (P.firstMoment f).1

end POVM

end QuantumTheory
