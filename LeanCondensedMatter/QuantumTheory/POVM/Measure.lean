import LeanCondensedMatter.QuantumTheory.POVM.Basic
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

/-- The scalar measure obtained by mixing vector measures with the spectral weights of a density
operator. This construction applies to arbitrary measurable outcomes. -/
def densityMeasure (ρ : DensityOperator H) (ν : H → Measure Ω) : Measure Ω :=
  Measure.sum fun a : EigenvectorIndex ρ.op =>
    ENNReal.ofReal a.1.1 • ν (eigenvectorFamily ρ.spectralTraceClass.compact a)

/-- Mixing normalized unit-vector measures gives a probability measure. -/
theorem densityMeasure_isProbabilityMeasure (ρ : DensityOperator H) (ν : H → Measure Ω)
    (hν : ∀ x, ‖x‖ = 1 → ν x Set.univ = 1) :
    IsProbabilityMeasure (densityMeasure ρ ν) where
  measure_univ := by
    rw [densityMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul,
      fun a : EigenvectorIndex ρ.op =>
        hν _ (eigenvectorFamily_norm_eq_one ρ a), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg ρ.eigenvalue_nonneg
      ρ.hasSum_eigenvalues_eq_one.summable, ρ.tsum_eigenvalues_eq_one]
    simp

/-- Integrating a represented scalar moment against the density mixture gives the trace mean. -/
theorem integral_densityMeasure_eq_observableExpectation (ρ : DensityOperator H)
    (ν : H → Measure Ω) (f : Ω → ℝ) (A : Observable H)
    (hf : Integrable f (densityMeasure ρ ν))
    (hν : ∀ x, (∫ y, f y ∂ν x) = diagonalExpectationValue A.1 A.2 x) :
    (∫ y, f y ∂densityMeasure ρ ν) = ρ.observableExpectation A := by
  have hsum := ρ.isTraceClass.hasSum_real_trace_comp_right_eigenvector ρ.isSelfAdjoint A.1 A.2
    (by simpa only [DensityOperator.expectation_apply] using ρ.expectation_observable A)
  unfold densityMeasure at *
  rw [integral_sum_measure hf, ← hsum.tsum_eq]
  apply tsum_congr
  intro a
  rw [integral_smul_measure, ENNReal.toReal_ofReal (ρ.eigenvalue_nonneg a), smul_eq_mul, hν]

namespace POVM

/-- A density state's Born measure is the positive mixture of its vector measures. -/
def bornMeasure (P : POVM H Ω) (ρ : DensityOperator H) : Measure Ω :=
  densityMeasure ρ P.vectorMeasure

/-- The Born measure is normalized. -/
instance bornMeasure_isProbabilityMeasure (P : POVM H Ω) (ρ : DensityOperator H) :
    IsProbabilityMeasure (P.bornMeasure ρ) :=
  densityMeasure_isProbabilityMeasure ρ P.vectorMeasure (fun x hx => by
    rw [P.vectorMeasure_univ, hx]; simp)

/-- The real mass of a measurable event is its lossless diagonal expectation. -/
theorem vectorMeasure_real_apply (P : POVM H Ω) (x : H) (s : Set Ω)
    (hs : MeasurableSet s) :
    (P.vectorMeasure x).real s = diagonalExpectationValue (P.effect s) (P.pos s hs).isSelfAdjoint x := by
  rw [measureReal_def, P.vectorMeasure_apply x s hs,
    ENNReal.toReal_ofReal (diagonalExpectationValue_nonneg _ (P.pos s hs) x)]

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
    rw [← coe_diagonalExpectationValue _ (P.pos s hs).isSelfAdjoint,
      ← coe_diagonalExpectationValue _ (Q.pos s hs).isSelfAdjoint,
      ← P.vectorMeasure_real_apply x s hs, ← Q.vectorMeasure_real_apply x s hs, h x]
  · rw [P.effect_nonmeasurable s hs, Q.effect_nonmeasurable s hs]

/-- Event probabilities are the represented moments of their indicator functions. -/
theorem bornMeasure_apply (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    P.bornMeasure ρ s =
      ENNReal.ofReal (ρ.observableExpectation ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩) := by
  have hconst : Integrable (1 : Ω → ℝ) (P.bornMeasure ρ) := integrable_const 1
  have hf : Integrable (s.indicator (1 : Ω → ℝ)) (P.bornMeasure ρ) :=
    Integrable.indicator hconst hs
  have h := integral_densityMeasure_eq_observableExpectation ρ P.vectorMeasure
    (s.indicator (1 : Ω → ℝ)) ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩ hf (fun x => by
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
  rw [Measure.map_apply hg hs, bornMeasure_apply _ _ _ hs,
    P.bornMeasure_apply ρ _ (hg hs)]
  apply congrArg ENNReal.ofReal
  have he : (⟨(P.map g hg).effect s, ((P.map g hg).pos s hs).isSelfAdjoint⟩ : Observable H) =
      ⟨P.effect (g ⁻¹' s), (P.pos _ (hg hs)).isSelfAdjoint⟩ :=
    Subtype.ext (P.map_effect g hg s hs)
  rw [he]

/-- The real mean of a measured random variable. As for Mathlib's Bochner integral,
physical use of this value requires integrability, expressed separately. -/
def measurementExpectation (P : POVM H Ω) (ρ : DensityOperator H)
    (f : Ω → ℝ) : ℝ :=
  ∫ x, f x ∂P.bornMeasure ρ

/-- Relabeling outcomes commutes with the probabilistic mean. -/
theorem measurementExpectation_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g)
    (f : N → ℝ) (hf : StronglyMeasurable f) :
    (P.map g hg).measurementExpectation ρ f =
      P.measurementExpectation ρ (f ∘ g) := by
  unfold measurementExpectation
  rw [P.bornMeasure_map ρ g hg, integral_map_of_stronglyMeasurable hg hf]
  rfl

/-- A bounded observable represents the first moment when its diagonal matrix elements
agree with the scalar spectral integrals for all vectors. This is an explicit representation
condition, not an assumed existence theorem. -/
def RepresentsFirstMoment (P : POVM H Ω) (f : Ω → ℝ) (A : Observable H) : Prop :=
  ∀ x : H, Integrable f (P.vectorMeasure x) ∧
    (∫ y, f y ∂P.vectorMeasure x) = diagonalExpectationValue A.1 A.2 x

/-- If an observable represents the scalar first moments, the integrable measurement mean
is exactly its real trace pairing in every density state. -/
theorem measurementExpectation_eq_observableExpectation
    (P : POVM H Ω) (ρ : DensityOperator H) (f : Ω → ℝ) (A : Observable H)
    (hf : Integrable f (P.bornMeasure ρ)) (hA : P.RepresentsFirstMoment f A) :
    P.measurementExpectation ρ f = ρ.observableExpectation A := by
  exact integral_densityMeasure_eq_observableExpectation ρ P.vectorMeasure f A hf
    (fun x => (hA x).2)

/-- Pure-state means are diagonal matrix elements of any represented first moment. -/
theorem measurementExpectation_pure (P : POVM H Ω) (ψ : StateVector H)
    (f : Ω → ℝ) (A : Observable H) (hf : Integrable f (P.bornMeasure (pure ψ)))
    (hA : P.RepresentsFirstMoment f A) :
    (P.measurementExpectation (pure ψ) f : ℂ) = inner ℂ ψ.1 (A.1 ψ.1) := by
  rw [P.measurementExpectation_eq_observableExpectation (pure ψ) f A hf hA,
    ← (pure ψ).expectation_observable A, DensityOperator.expectation_pure]

end POVM

end QuantumTheory
