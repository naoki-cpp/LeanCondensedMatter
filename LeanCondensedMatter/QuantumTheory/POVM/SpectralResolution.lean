import LeanCondensedMatter.Analysis.Operator.Spectral.CyclicSpectral
import LeanCondensedMatter.Analysis.Operator.POVM.Basic
import LeanCondensedMatter.QuantumTheory.POVM.Measure

/-!
# Spectral resolution of bounded observables

Indicators in the cyclic L² calculus give the projections of a normalized PVM.
Their inner products encode intersection of events, proving multiplicativity.
The density-state spectral measure is the Born measure of this PVM.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Observable

/-- The normalized spectral POVM constructed without any eigenbasis assumption. -/
private def spectralPOVM (A : Observable H) : POVM H (spectrum ℝ A.1) where
  vectorMeasure := ContinuousLinearMap.vectorSpectralMeasure A
  vectorMeasure_univ := ContinuousLinearMap.vectorSpectralMeasure_univ A
  eventLinear s hs := (ContinuousLinearMap.spectralEvent A s hs).1.toLinearMap
  eventLinear_diagonal s hs x := by
    change inner ℂ ((ContinuousLinearMap.spectralEvent A s hs).1 x) x = _
    rw [← coe_diagonalExpectationValue _ (ContinuousLinearMap.spectralEvent A s hs).2,
      ContinuousLinearMap.spectralEvent_diagonal A s hs x]

private theorem spectralPOVM_effect (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : A.spectralPOVM.effect s = (ContinuousLinearMap.spectralEvent A s hs).1 := by
  ext x
  rw [A.spectralPOVM.effect_apply s hs]
  rfl

/-- Spectral projections multiply by intersection of measurable events. -/
def spectralPVM (A : Observable H) : PVM H (spectrum ℝ A.1) where
  toPOVM := A.spectralPOVM
  effect_inter s t hs ht := by
    rw [A.spectralPOVM_effect s hs, A.spectralPOVM_effect t ht,
      A.spectralPOVM_effect (s ∩ t) (hs.inter ht)]
    exact ContinuousLinearMap.spectralEvent_mul A s t hs ht

/-- The spectral measurement on the real line, rather than its spectrum subtype. -/
def spectralPVMReal (A : Observable H) : PVM H ℝ :=
  A.spectralPVM.map Subtype.val measurable_subtype_coe

/-- The Born measure on the real spectrum of an observable. -/
abbrev spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  bornMeasure A.spectralPVM.toPOVM ρ

/-- All everywhere square-integrable spectral functions have their operator-integral
representation in the canonical sharp measurement. -/
theorem spectralPVM_represents_integral (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    A.spectralPVM.toPOVM.RepresentsFirstMoment f (ContinuousLinearMap.spectralOperatorIntegral A f hf) :=
  fun x => ⟨MemLp.integrable (by norm_num) (hf x), (ContinuousLinearMap.spectralOperatorIntegral_diagonal A f hf x).symm⟩

/-- Bounded measurable spectral functions have the Born-integral trace representation. -/
theorem measurementExpectation_spectralOperatorIntegral (A : Observable H)
    (ρ : DensityOperator H) (f : spectrum ℝ A.1 → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) :
    let B := ContinuousLinearMap.spectralOperatorIntegral A f
      (fun x => by
        letI : IsFiniteMeasure (ContinuousLinearMap.vectorSpectralMeasure A x) :=
          ContinuousLinearMap.vectorSpectralMeasure_isFiniteMeasure A x
        exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
    QuantumTheory.measurementExpectation A.spectralPVM.toPOVM ρ f =
      Complex.selfAdjointEquiv ⟨ρ.expectation B.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric B.2.isSymmetric⟩ :=
  QuantumTheory.measurementExpectation_eq_real_expectation A.spectralPVM.toPOVM ρ f _
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)))
    (A.spectralPVM_represents_integral f _)

/-- Continuous functional calculus represents the corresponding spectral integral. -/
theorem spectralPVM_represents_continuous (A : Observable H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    A.spectralPVM.toPOVM.RepresentsFirstMoment (fun x => f x)
      ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ := by
  intro x
  refine ⟨f.1.2.integrable_of_hasCompactSupport f.2, ?_⟩
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right]
  exact ContinuousLinearMap.integral_vectorSpectralMeasure A x f

/-- Continuous functions recover the original continuous functional calculus. -/
theorem spectralOperatorIntegral_continuous (A : Observable H) (f : C(spectrum ℝ A.1, ℝ))
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    (ContinuousLinearMap.spectralOperatorIntegral A f hf).1 = cfcHom A.2 f :=
  congrArg Subtype.val ((A.spectralPVM_represents_integral f hf).unique
    (A.spectralPVM_represents_continuous ⟨f, HasCompactSupport.of_compactSpace f⟩))

/-- Continuous test functions have the functional-calculus trace representation. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ x, f x ∂A.spectralMeasure ρ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) := by
  let B : Observable H := ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩
  exact (congrArg Complex.ofReal (QuantumTheory.measurementExpectation_eq_real_expectation A.spectralPVM.toPOVM
    ρ (fun x => f x) B (f.1.2.integrable_of_hasCompactSupport f.2)
    (A.spectralPVM_represents_continuous f))).trans (Complex.coe_selfAdjointEquiv _)

/-- The physical mean is the general measurement expectation of the spectral coordinate. -/
def measurementExpectation (A : Observable H) (ρ : DensityOperator H) : ℝ :=
  QuantumTheory.measurementExpectation A.spectralPVM.toPOVM ρ Subtype.val

/-- Every bounded self-adjoint observable is represented by the first moment of its PVM. -/
theorem spectralPVM_represents (A : Observable H) :
    A.spectralPVM.toPOVM.RepresentsFirstMoment Subtype.val A := by
  let f : C_c(spectrum ℝ A.1, ℝ) :=
    ⟨(ContinuousMap.id ℝ).restrict (spectrum ℝ A.1), HasCompactSupport.of_compactSpace _⟩
  have h := A.spectralPVM_represents_continuous f
  have he : (⟨cfcHom A.2 f.toContinuousMap,
      cfcHom_predicate A.2 f.toContinuousMap⟩ : Observable H) = A := by
    apply Subtype.ext
    exact cfcHom_id A.2
  rw [he] at h
  exact h

/-- The spectral measurement mean equals the bounded trace expectation. -/
theorem measurementExpectation_eq_real_expectation (A : Observable H)
    (ρ : DensityOperator H) :
    A.measurementExpectation ρ = Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩ :=
  QuantumTheory.measurementExpectation_eq_real_expectation A.spectralPVM.toPOVM ρ Subtype.val A
    (continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    A.spectralPVM_represents

/-- Continuous test-function representations uniquely determine all spectral event effects. -/
theorem spectralPVM_effect_unique (A : Observable H) (P : PVM H (spectrum ℝ A.1))
    (hP : ∀ f : C_c(spectrum ℝ A.1, ℝ),
      P.toPOVM.RepresentsFirstMoment (fun x => f x)
        ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩)
    (s : Set (spectrum ℝ A.1)) :
    P.effect s = A.spectralPVM.effect s := by
  apply POVM.effect_eq_of_vectorMeasure_eq
  intro x
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact ((hP f x).2).trans (A.spectralPVM_represents_continuous f x).2.symm

end Observable

end QuantumTheory
