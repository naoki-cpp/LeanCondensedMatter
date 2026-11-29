import LeanCondensedMatter.QuantumTheory.POVM.DiscreteMeasure
import LeanCondensedMatter.QuantumTheory.DensityOperator.ObservableExpectation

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
variable {M : Type*} [Fintype M]

namespace POVM

/-- The probabilistic mean of a real-valued measurement result. -/
noncomputable def measurementExpectation (P : POVM H M) (ρ : DensityOperator H)
    (f : M → ℝ) : ℝ :=
  letI : MeasurableSpace M := ⊤
  P.toMeasurePOVM.measurementExpectation ρ f

/-- The integral over the finite Born measure is its familiar weighted sum. -/
theorem measurementExpectation_eq_sum (P : POVM H M) (ρ : DensityOperator H)
    (f : M → ℝ) :
    P.measurementExpectation ρ f = ∑ m, f m * (probNNReal P ρ m : ℝ) := by
  classical
  letI : MeasurableSpace M := ⊤
  letI : MeasurableSingletonClass M := ⟨fun _ => trivial⟩
  change (∫ m, f m ∂P.toMeasurePOVM.bornMeasure ρ) = _
  rw [P.toMeasurePOVM_bornMeasure ρ]
  rw [← Measure.sum_smul_dirac (P.bornMeasure ρ),
    integral_sum_dirac (fun m => by rw [P.bornMeasure_singleton ρ m]; simp), tsum_fintype]
  simp [P.bornMeasure_singleton, smul_eq_mul, mul_comm]

/-- The first-moment operator of a real-valued finite measurement. -/
noncomputable def firstMoment (P : POVM H M) (f : M → ℝ) : H →L[ℂ] H :=
  ∑ m, (f m : ℂ) • P.E m

/-- Real measurement values give a self-adjoint first-moment operator. -/
theorem firstMoment_isSelfAdjoint (P : POVM H M) (f : M → ℝ) :
    IsSelfAdjoint (P.firstMoment f) := by
  rw [isSelfAdjoint_iff, firstMoment, star_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [star_smul, (P.pos m).isSelfAdjoint.star_eq]
  simp

/-- The first moment considered as a bounded observable. -/
noncomputable def firstMomentObservable (P : POVM H M) (f : M → ℝ) : Observable H :=
  ⟨P.firstMoment f, P.firstMoment_isSelfAdjoint f⟩

/-- The probabilistic mean is exactly the complex trace functional of the first moment. -/
theorem expectation_firstMoment (P : POVM H M) (ρ : DensityOperator H) (f : M → ℝ) :
    ρ.expectation (P.firstMoment f) = (P.measurementExpectation ρ f : ℂ) := by
  classical
  simp only [firstMoment, map_sum, map_smul, smul_eq_mul,
    DensityOperator.expectation_effect_eq_probNNReal]
  rw [measurementExpectation_eq_sum]
  push_cast
  rfl

/-- The measurement mean agrees with the real observable expectation of the first moment. -/
theorem measurementExpectation_eq_observableExpectation
    (P : POVM H M) (ρ : DensityOperator H) (f : M → ℝ) :
    P.measurementExpectation ρ f = ρ.observableExpectation (P.firstMomentObservable f) := by
  apply Complex.ofReal_injective
  rw [← ρ.expectation_observable (P.firstMomentObservable f)]
  exact (P.expectation_firstMoment ρ f).symm

/-- In a pure state, the probabilistic mean is the first moment's diagonal matrix element. -/
theorem measurementExpectation_pure (P : POVM H M) (ψ : StateVector H) (f : M → ℝ) :
    (P.measurementExpectation (pure ψ) f : ℂ) =
      inner ℂ ψ.1 (P.firstMoment f ψ.1) := by
  rw [← P.expectation_firstMoment (pure ψ) f]
  exact DensityOperator.expectation_pure ψ (P.firstMoment f)

end POVM

end QuantumTheory
