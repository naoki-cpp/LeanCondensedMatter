import LeanCondensedMatter.Analysis.Operator.Spectral.CyclicSpectral
import LeanCondensedMatter.Analysis.Operator.POVM.Moment

/-!
# Spectral projection-valued measures

The spectral projections of a bounded self-adjoint operator form a normalized PVM.
Spectral integration agrees with first moments and continuous functional calculus.
-/

noncomputable section

namespace ContinuousLinearMap

open MeasureTheory
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized spectral POVM constructed without any eigenbasis assumption. -/
private def spectralPOVM (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : POVM H (spectrum ℝ A.1) where
  vectorMeasure := ContinuousLinearMap.vectorSpectralMeasure A
  vectorMeasure_univ := ContinuousLinearMap.vectorSpectralMeasure_univ A
  eventLinear s hs := (ContinuousLinearMap.spectralEvent A s hs).1.toLinearMap
  eventLinear_diagonal s hs x := by
    change inner ℂ ((ContinuousLinearMap.spectralEvent A s hs).1 x) x = _
    rw [← coe_diagonalExpectationValue _ (ContinuousLinearMap.spectralEvent A s hs).2,
      ContinuousLinearMap.spectralEvent_diagonal A s hs x]

private theorem spectralPOVM_effect (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : (spectralPOVM A).effect s = (ContinuousLinearMap.spectralEvent A s hs).1 := by
  ext x
  rw [(spectralPOVM A).effect_apply s hs]
  rfl

/-- Spectral projections multiply by intersection of measurable events. -/
def spectralPVM (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : PVM H (spectrum ℝ A.1) where
  toPOVM := spectralPOVM A
  effect_inter s t hs ht := by
    rw [spectralPOVM_effect A s hs, spectralPOVM_effect A t ht,
      spectralPOVM_effect A (s ∩ t) (hs.inter ht)]
    exact ContinuousLinearMap.spectralEvent_mul A s t hs ht

/-- The spectral measurement on the real line, rather than its spectrum subtype. -/
def spectralPVMReal (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : PVM H ℝ :=
  (spectralPVM A).map Subtype.val measurable_subtype_coe

/-- All everywhere square-integrable spectral functions have their operator-integral
representation in the canonical sharp measurement. -/
theorem spectralPVM_represents_integral (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment f (ContinuousLinearMap.spectralOperatorIntegral A f hf) :=
  fun x => ⟨MemLp.integrable (by norm_num) (hf x), (ContinuousLinearMap.spectralOperatorIntegral_diagonal A f hf x).symm⟩

/-- Continuous functional calculus represents the corresponding spectral integral. -/
theorem spectralPVM_represents_continuous (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment (fun x => f x)
      ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ := by
  intro x
  refine ⟨f.1.2.integrable_of_hasCompactSupport f.2, ?_⟩
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right]
  exact ContinuousLinearMap.integral_vectorSpectralMeasure A x f

/-- Continuous functions recover the original continuous functional calculus. -/
theorem spectralOperatorIntegral_continuous (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : C(spectrum ℝ A.1, ℝ))
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    (ContinuousLinearMap.spectralOperatorIntegral A f hf).1 = cfcHom A.2 f :=
  congrArg Subtype.val ((spectralPVM_represents_integral A f hf).unique
    (spectralPVM_represents_continuous A ⟨f, HasCompactSupport.of_compactSpace f⟩))

/-- Every bounded self-adjoint observable is represented by the first moment of its PVM. -/
theorem spectralPVM_represents (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment Subtype.val A := by
  let f : C_c(spectrum ℝ A.1, ℝ) :=
    ⟨(ContinuousMap.id ℝ).restrict (spectrum ℝ A.1), HasCompactSupport.of_compactSpace _⟩
  have h := spectralPVM_represents_continuous A f
  have he : (⟨cfcHom A.2 f.toContinuousMap,
      cfcHom_predicate A.2 f.toContinuousMap⟩ : { T : H →L[ℂ] H // IsSelfAdjoint T }) = A := by
    apply Subtype.ext
    exact cfcHom_id A.2
  rw [he] at h
  exact h

/-- Continuous test-function representations uniquely determine all spectral event effects. -/
theorem spectralPVM_effect_unique (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (P : PVM H (spectrum ℝ A.1))
    (hP : ∀ f : C_c(spectrum ℝ A.1, ℝ),
      P.toPOVM.RepresentsFirstMoment (fun x => f x)
        ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩)
    (s : Set (spectrum ℝ A.1)) :
    P.effect s = (spectralPVM A).effect s := by
  apply POVM.effect_eq_of_vectorMeasure_eq
  intro x
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact ((hP f x).2).trans (spectralPVM_represents_continuous A f x).2.symm

/-- Finite-valued spectral integration is the first moment of the relabeled measurement. -/
theorem spectralOperatorIntegral_eq_firstMoment_map (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]
    (g : spectrum ℝ A.1 → M) (hg : Measurable g) (f : M → ℝ)
    (hf : ∀ x, MemLp (f ∘ g) 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    ContinuousLinearMap.spectralOperatorIntegral A (f ∘ g) hf = ((spectralPVM A).toPOVM.map g hg).firstMoment f :=
  (spectralPVM_represents_integral A (f ∘ g) hf).unique
    (((spectralPVM A).toPOVM.map g hg).firstMoment_represents f).comp_map


end ContinuousLinearMap
