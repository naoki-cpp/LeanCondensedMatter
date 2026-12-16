import LeanCondensedMatter.Math.OperatorTheory.POVM.SpectralResolution
import LeanCondensedMatter.QuantumTheory.POVM.Measure

/-!
# Spectral resolution of bounded observables

The density-state spectral measure and its mean are obtained from the mathematical spectral PVM.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Observable

/-- The Born measure on the real spectrum of an observable. -/
abbrev spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  bornMeasure (spectralPVM A).toPOVM ρ

/-- Bounded measurable spectral functions have the Born-integral trace representation. -/
theorem measurementExpectation_spectralOperatorIntegral (A : Observable H)
    (ρ : DensityOperator H) (f : spectrum ℝ A.1 → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) :
    let B := ContinuousLinearMap.spectralOperatorIntegral A f
      (fun x => by
        letI := ContinuousLinearMap.vectorSpectralMeasure_isFiniteMeasure A x
        exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
    QuantumTheory.measurementExpectation (spectralPVM A).toPOVM ρ f =
      Complex.selfAdjointEquiv ⟨ρ.expectation B.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric B.2.isSymmetric⟩ :=
  QuantumTheory.measurementExpectation_eq_real_expectation (spectralPVM A).toPOVM ρ f _
    (Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
    (spectralPVM_represents_integral A f _)

/-- Continuous test functions have the functional-calculus trace representation. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ x, f x ∂A.spectralMeasure ρ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) := by
  have h := QuantumTheory.measurementExpectation_eq_real_expectation (spectralPVM A).toPOVM ρ
    (fun x => f x) _ (f.1.2.integrable_of_hasCompactSupport f.2) (spectralPVM_represents_continuous A f)
  exact (congrArg Complex.ofReal h).trans (Complex.coe_selfAdjointEquiv _)

/-- The physical mean is the general measurement expectation of the spectral coordinate. -/
def measurementExpectation (A : Observable H) (ρ : DensityOperator H) : ℝ :=
  QuantumTheory.measurementExpectation (spectralPVM A).toPOVM ρ Subtype.val

/-- The spectral measurement mean equals the bounded trace expectation. -/
theorem measurementExpectation_eq_real_expectation (A : Observable H)
    (ρ : DensityOperator H) :
    A.measurementExpectation ρ = Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩ :=
  QuantumTheory.measurementExpectation_eq_real_expectation (spectralPVM A).toPOVM ρ Subtype.val A
    (continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (spectralPVM_represents A)

variable [FiniteDimensional ℂ H]

/-- The entire Born distribution agrees after merging equal eigenvalue labels. -/
theorem eigenbasisPVM_bornMeasure_map (A : Observable H) (ρ : DensityOperator H) :
    Measure.map (spectralPoint A) (bornMeasure (eigenbasisPVM A).toPOVM ρ) =
      A.spectralMeasure ρ := by
  rw [← bornMeasure_map _ ρ _ Measurable.of_discrete]
  change bornMeasure ((eigenbasisPVM A).map (spectralPoint A) Measurable.of_discrete).toPOVM ρ = _
  rw [eigenbasisPVM_map_spectralPoint A]

/-- The finite eigenbasis measurement gives the same mean as the general scalar spectral measure. -/
theorem measurementExpectation_eq_discrete (A : Observable H) (ρ : DensityOperator H) :
    A.measurementExpectation ρ =
      QuantumTheory.measurementExpectation (eigenbasisPVM A).toPOVM ρ (spectralValue A) := by
  change (∫ t, (t : ℝ) ∂A.spectralMeasure ρ) = _
  rw [← eigenbasisPVM_bornMeasure_map A ρ]
  exact integral_map_of_stronglyMeasurable Measurable.of_discrete
    continuous_subtype_val.stronglyMeasurable

end Observable

end QuantumTheory
