import LeanCondensedMatter.QuantumTheory.POVM.Basic
import LeanCondensedMatter.QuantumTheory.DensityOperator.ObservableExpectation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Measurements on measurable outcome spaces

Positive operator-valued measures are normalized on the entire outcome space. Their weak
diagonal measures encode countable additivity without imposing operator-norm convergence.
Born measures are derived by mixing these scalar measures with the density operator's
spectral weights. Discrete, continuous and mixed distributions are all permitted.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace POVM

/-- A density state's Born measure is the positive mixture of its vector measures. -/
def bornMeasure (P : POVM H Ω) (ρ : DensityOperator H) : Measure Ω :=
  Measure.sum fun a : EigenvectorIndex ρ.op =>
    ENNReal.ofReal a.1.1 • P.vectorMeasure (eigenvectorFamily ρ.spectralTraceClass.compact a)

/-- The Born measure is normalized. -/
instance bornMeasure_isProbabilityMeasure (P : POVM H Ω) (ρ : DensityOperator H) :
    IsProbabilityMeasure (P.bornMeasure ρ) where
  measure_univ := by
    rw [bornMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, P.vectorMeasure_univ,
      eigenvectorFamily_norm_eq_one ρ, one_pow, ENNReal.ofReal_one, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg ρ.eigenvalue_nonneg
      ρ.hasSum_eigenvalues_eq_one.summable, ρ.tsum_eigenvalues_eq_one]
    simp

/-- The real mean of a measured random variable. As for Mathlib's Bochner integral,
physical use of this value requires integrability, expressed separately. -/
def measurementExpectation (P : POVM H Ω) (ρ : DensityOperator H)
    (f : Ω → ℝ) : ℝ :=
  ∫ x, f x ∂P.bornMeasure ρ

/-- A bounded observable represents the first moment when its diagonal matrix elements
agree with the scalar spectral integrals for all vectors. This is an explicit representation
condition, not an assumed existence theorem. -/
def RepresentsFirstMoment (P : POVM H Ω) (f : Ω → ℝ) (A : Observable H) : Prop :=
  ∀ x : H, Integrable f (P.vectorMeasure x) ∧
    (∫ y, f y ∂P.vectorMeasure x) = diagonalExpectationValue A.1 A.2 x

/-- A represented first moment is uniquely determined by the scalar integrals. -/
theorem RepresentsFirstMoment.unique {P : POVM H Ω} {f : Ω → ℝ} {A B : Observable H}
    (hA : P.RepresentsFirstMoment f A) (hB : P.RepresentsFirstMoment f B) : A = B := by
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ (A.1 x) x = inner ℂ (B.1 x) x
  rw [← coe_diagonalExpectationValue A.1 A.2 x,
    ← coe_diagonalExpectationValue B.1 B.2 x, ← (hA x).2, (hB x).2]

/-- A first moment of a relabeled measurement represents the pulled-back function. -/
theorem RepresentsFirstMoment.comp_map {N : Type*} [MeasurableSpace N]
    {P : POVM H Ω} {g : Ω → N} {hg : Measurable g} {f : N → ℝ} {A : Observable H}
    (hA : (P.map g hg).RepresentsFirstMoment f A) :
    P.RepresentsFirstMoment (f ∘ g) A := by
  intro x
  have h := hA x
  change Integrable f (Measure.map g (P.vectorMeasure x)) ∧
    (∫ y, f y ∂Measure.map g (P.vectorMeasure x)) = _ at h
  exact ⟨(integrable_map_measure h.1.aestronglyMeasurable hg.aemeasurable).mp h.1,
    (integral_map hg.aemeasurable h.1.aestronglyMeasurable).symm.trans h.2⟩

/-- If an observable represents the scalar first moments, the integrable measurement mean
is exactly its real trace pairing in every density state. -/
theorem measurementExpectation_eq_observableExpectation
    (P : POVM H Ω) (ρ : DensityOperator H) (f : Ω → ℝ) (A : Observable H)
    (hf : Integrable f (P.bornMeasure ρ)) (hA : P.RepresentsFirstMoment f A) :
    P.measurementExpectation ρ f = ρ.observableExpectation A := by
  have hsum := ρ.hasSum_observableExpectation A
  unfold measurementExpectation
  unfold bornMeasure at *
  rw [integral_sum_measure hf, ← hsum.tsum_eq]
  apply tsum_congr
  intro a
  rw [integral_smul_measure, ENNReal.toReal_ofReal (ρ.eigenvalue_nonneg a), smul_eq_mul, (hA _).2]

/-- All effects are determined by the scalar vector measures. -/
theorem effect_eq_of_vectorMeasure_eq (P Q : POVM H Ω)
    (h : ∀ x, P.vectorMeasure x = Q.vectorMeasure x) (s : Set Ω) :
    P.effect s = Q.effect s := by
  classical
  by_cases hs : MeasurableSet s
  · apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map _ _).mp
    intro x
    change inner ℂ (P.effect s x) x = inner ℂ (Q.effect s x) x
    rw [P.effect_diagonal x s hs, Q.effect_diagonal x s hs, h x]
  · rw [P.effect_nonmeasurable s hs, Q.effect_nonmeasurable s hs]

/-- Event probabilities are the represented moments of their indicator functions. -/
theorem bornMeasure_apply (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    P.bornMeasure ρ s =
      ENNReal.ofReal (ρ.observableExpectation ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩) := by
  have hf : Integrable (s.indicator (1 : Ω → ℝ)) (P.bornMeasure ρ) :=
    (integrable_const 1).indicator hs
  have h := P.measurementExpectation_eq_observableExpectation ρ
    (s.indicator (1 : Ω → ℝ)) ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩ hf (fun x => by
      refine ⟨(integrable_const 1).indicator hs, ?_⟩
      rw [integral_indicator_one hs, P.vectorMeasure_real_apply x s hs])
  change (∫ y, s.indicator (1 : Ω → ℝ) y ∂P.bornMeasure ρ) = _ at h
  rw [integral_indicator_one hs] at h
  rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For a normalized vector, the Born measure is its scalar diagonal measure. -/
theorem bornMeasure_pure (P : POVM H Ω) (ψ : StateVector H) :
    P.bornMeasure (pure ψ) = P.vectorMeasure ψ.1 := by
  ext s hs
  rw [P.bornMeasure_apply _ s hs, P.vectorMeasure_apply ψ.1 s hs]
  apply congrArg ENNReal.ofReal
  apply Complex.ofReal_injective
  rw [← (pure ψ).expectation_observable ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩,
    DensityOperator.expectation_pure, coe_diagonalExpectationValue_right]

/-- Relabeling outcomes pushes the Born measure forward. -/
theorem bornMeasure_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g) :
    (P.map g hg).bornMeasure ρ = Measure.map g (P.bornMeasure ρ) := by
  ext s hs
  rw [Measure.map_apply hg hs]
  simp only [bornMeasure, Measure.sum_apply _ hs, Measure.sum_apply _ (hg hs),
    Measure.smul_apply, POVM.map, Measure.map_apply hg hs]

/-- Relabeling outcomes commutes with the probabilistic mean. -/
theorem measurementExpectation_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g)
    (f : N → ℝ) (hf : StronglyMeasurable f) :
    (P.map g hg).measurementExpectation ρ f =
      P.measurementExpectation ρ (f ∘ g) := by
  unfold measurementExpectation
  rw [P.bornMeasure_map ρ g hg, integral_map_of_stronglyMeasurable hg hf]
  rfl

/-- Pure-state means are diagonal matrix elements of any represented first moment. -/
theorem measurementExpectation_pure (P : POVM H Ω) (ψ : StateVector H)
    (f : Ω → ℝ) (A : Observable H) (hA : P.RepresentsFirstMoment f A) :
    (P.measurementExpectation (pure ψ) f : ℂ) = inner ℂ ψ.1 (A.1 ψ.1) := by
  rw [measurementExpectation, P.bornMeasure_pure, (hA ψ.1).2,
    coe_diagonalExpectationValue_right]

end POVM

end QuantumTheory
