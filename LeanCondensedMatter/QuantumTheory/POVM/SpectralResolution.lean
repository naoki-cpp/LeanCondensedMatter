import LeanCondensedMatter.QuantumTheory.POVM.CyclicSpectral
import LeanCondensedMatter.QuantumTheory.POVM.PVM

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

private theorem spectralIndicator_memLp (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    MemLp (s.indicator (1 : spectrum ℝ A.1 → ℝ)) 2 (A.vectorSpectralMeasure x) :=
  memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

private def spectralEvent (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : Observable H :=
  A.spectralOperatorIntegral (s.indicator 1) (A.spectralIndicator_memLp s hs)

private theorem spectralEvent_diagonal (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    diagonalExpectationValue (A.spectralEvent s hs).1 (A.spectralEvent s hs).2 x =
      (A.vectorSpectralMeasure x).real s := by
  rw [spectralEvent, spectralOperatorIntegral_diagonal, integral_indicator_one hs]

private theorem spectralEvent_positive (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : (A.spectralEvent s hs).1.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := A.spectralEvent_diagonal s hs x
  rw [← coe_diagonalExpectationValue _ (A.spectralEvent s hs).2, h]
  constructor
  · simp
  · positivity

private theorem spectralEvent_univ (A : Observable H) :
    (A.spectralEvent Set.univ MeasurableSet.univ).1 = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ ((A.spectralEvent Set.univ MeasurableSet.univ).1 x) x = inner ℂ x x
  rw [← coe_diagonalExpectationValue _ (A.spectralEvent Set.univ MeasurableSet.univ).2,
    A.spectralEvent_diagonal, measureReal_def, A.vectorSpectralMeasure_univ,
    ENNReal.toReal_ofReal (by positivity)]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  exact inner_self_ofReal_re x

private theorem spectralEvent_apply (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    (A.spectralEvent s hs).1 x =
      A.spectralL2 x (indicatorConstLp 2 hs (measure_ne_top (A.vectorSpectralMeasure x) s)
        (1 : ℝ)) := rfl

/-- The normalized spectral POVM constructed without any eigenbasis assumption. -/
private def spectralPOVM (A : Observable H) : POVM H (spectrum ℝ A.1) := by
  classical
  refine {
    effect := fun s => if hs : MeasurableSet s then (A.spectralEvent s hs).1 else 0
    pos := fun s hs => by simpa only [dite_eq_left hs] using A.spectralEvent_positive s hs
    effect_nonmeasurable := fun s hs => dite_eq_right hs
    effect_univ := by simpa only [dite_eq_left MeasurableSet.univ] using A.spectralEvent_univ
    vectorMeasure := A.vectorSpectralMeasure
    vectorMeasure_apply := ?_ }
  intro x s hs
  have h : diagonalExpectationValue (if h : MeasurableSet s then (A.spectralEvent s h).1 else 0)
      (by simpa only [dite_eq_left hs] using (A.spectralEvent s hs).2) x =
      (A.vectorSpectralMeasure x).real s := by
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue, dite_eq_left hs, ← A.spectralEvent_diagonal s hs x,
      coe_diagonalExpectationValue]
  rw [h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem spectralPOVM_effect (A : Observable H) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : A.spectralPOVM.effect s = (A.spectralEvent s hs).1 := by
  classical
  exact dite_eq_left hs

/-- Spectral projections multiply by intersection of measurable events. -/
def spectralPVM (A : Observable H) : PVM H (spectrum ℝ A.1) where
  toPOVM := A.spectralPOVM
  effect_inter s t hs ht := by
    change A.spectralPOVM.effect s * A.spectralPOVM.effect t = A.spectralPOVM.effect (s ∩ t)
    rw [A.spectralPOVM_effect s hs, A.spectralPOVM_effect t ht,
      A.spectralPOVM_effect (s ∩ t) (hs.inter ht)]
    apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map _ _).mp
    intro x
    change inner ℂ ((A.spectralEvent s hs).1 ((A.spectralEvent t ht).1 x)) x =
      inner ℂ ((A.spectralEvent (s ∩ t) (hs.inter ht)).1 x) x
    rw [(A.spectralEvent s hs).2.isSymmetric, A.spectralEvent_apply t ht,
      A.spectralEvent_apply s hs, A.spectralL2_inner,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      Set.inter_comm t s, ← A.spectralEvent_diagonal (s ∩ t) (hs.inter ht) x,
      coe_diagonalExpectationValue]

/-- The spectral measurement on the real line, rather than its spectrum subtype. -/
def spectralPVMReal (A : Observable H) : PVM H ℝ :=
  A.spectralPVM.map Subtype.val measurable_subtype_coe

/-- The Born measure on the real spectrum of an observable. -/
abbrev spectralMeasure (A : Observable H) (ρ : DensityOperator H) : Measure (spectrum ℝ A.1) :=
  A.spectralPVM.toPOVM.bornMeasure ρ

/-- All everywhere square-integrable spectral functions have their operator-integral
representation in the canonical sharp measurement. -/
theorem spectralPVM_represents_integral (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) :
    A.spectralPVM.toPOVM.RepresentsFirstMoment f (A.spectralOperatorIntegral f hf) :=
  fun x => ⟨MemLp.integrable (by norm_num) (hf x), (A.spectralOperatorIntegral_diagonal f hf x).symm⟩

/-- Bounded measurable spectral functions are square integrable in every vector measure. -/
theorem spectralMemLp_of_bounded (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) (x : H) :
    MemLp f 2 (A.vectorSpectralMeasure x) :=
  MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Bounded measurable spectral functions have the Born-integral trace representation. -/
theorem measurementExpectation_spectralOperatorIntegral (A : Observable H)
    (ρ : DensityOperator H) (f : spectrum ℝ A.1 → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) :
    A.spectralPVM.toPOVM.measurementExpectation ρ f =
      ρ.observableExpectation (A.spectralOperatorIntegral f
        (A.spectralMemLp_of_bounded f hf C hC)) :=
  A.spectralPVM.toPOVM.measurementExpectation_eq_observableExpectation ρ f _
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)))
    (A.spectralPVM_represents_integral f _)

/-- Continuous functional calculus represents the corresponding spectral integral. -/
theorem spectralPVM_represents_continuous (A : Observable H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    A.spectralPVM.toPOVM.RepresentsFirstMoment (fun x => f x)
      ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ := by
  have hf (x : H) : MemLp (fun t => f t) 2 (A.vectorSpectralMeasure x) :=
    f.1.2.memLp_of_hasCompactSupport f.2
  have he : A.spectralOperatorIntegral (fun t => f t) hf =
      ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ :=
    Subtype.ext (A.spectralOperatorIntegral_continuous f.toContinuousMap hf)
  rw [← he]
  exact A.spectralPVM_represents_integral _ hf

/-- Continuous test functions have the functional-calculus trace representation. -/
theorem integral_spectralMeasure (A : Observable H) (ρ : DensityOperator H)
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    Complex.ofReal (∫ x, f x ∂A.spectralMeasure ρ) =
      ρ.expectation (cfcHom A.2 f.toContinuousMap) := by
  let B : Observable H := ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩
  have hf : Integrable (fun x => f x) (A.spectralMeasure ρ) :=
    f.1.2.integrable_of_hasCompactSupport f.2
  have h := A.spectralPVM.toPOVM.measurementExpectation_eq_observableExpectation ρ
    (fun x => f x) B hf (A.spectralPVM_represents_continuous f)
  exact (congrArg Complex.ofReal h).trans (ρ.expectation_observable B).symm

/-- The vector spectral measure of a normalized state agrees with its Born measure. -/
theorem vectorSpectralMeasure_eq_pure (A : Observable H) (ψ : StateVector H) :
    A.vectorSpectralMeasure ψ.1 = A.spectralMeasure (pure ψ) :=
  (A.spectralPVM.toPOVM.bornMeasure_pure ψ).symm

/-- The physical mean is the general measurement expectation of the spectral coordinate. -/
def measurementExpectation (A : Observable H) (ρ : DensityOperator H) : ℝ :=
  A.spectralPVM.toPOVM.measurementExpectation ρ Subtype.val

/-- The spectral measurement mean equals the bounded trace expectation. -/
theorem measurementExpectation_eq_observableExpectation (A : Observable H)
    (ρ : DensityOperator H) :
    A.measurementExpectation ρ = ρ.observableExpectation A := by
  let f : C_c(spectrum ℝ A.1, ℝ) :=
    ⟨(ContinuousMap.id ℝ).restrict (spectrum ℝ A.1), HasCompactSupport.of_compactSpace _⟩
  have h := A.integral_spectralMeasure ρ f
  change Complex.ofReal (A.measurementExpectation ρ) =
    ρ.expectation (cfcHom A.2 ((ContinuousMap.id ℝ).restrict (spectrum ℝ A.1))) at h
  rw [cfcHom_id] at h
  exact Complex.ofReal_injective (h.trans (ρ.expectation_observable A))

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

/-- The real-line and spectrum-subtype measurements have the same mean. -/
theorem spectralPVMReal_expectation (A : Observable H) (ρ : DensityOperator H) :
    A.spectralPVMReal.toPOVM.measurementExpectation ρ id = A.measurementExpectation ρ :=
  A.spectralPVM.toPOVM.measurementExpectation_map ρ Subtype.val measurable_subtype_coe id
    continuous_id.stronglyMeasurable

end Observable

end QuantumTheory
