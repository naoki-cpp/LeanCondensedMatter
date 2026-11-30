import LeanCondensedMatter.Analysis.Operator.POVM.Moment
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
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

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace QuantumTheory

/-- Construct the Born measure as the spectral mixture of the vector measures. -/
def bornMeasure (P : POVM H Ω) (ρ : DensityOperator H) : Measure Ω :=
  Measure.sum fun a : EigenvectorIndex ρ.op =>
    ENNReal.ofReal a.1.1 • P.vectorMeasure (eigenvectorFamily ρ.spectralTraceClass.compact a)

/-- The Born measure is normalized. -/
instance bornMeasure_isProbabilityMeasure (P : POVM H Ω) (ρ : DensityOperator H) :
    IsProbabilityMeasure (bornMeasure P ρ) where
  measure_univ := by
    rw [bornMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, P.vectorMeasure_univ,
      eigenvectorFamily_norm_eq_one ρ, one_pow, ENNReal.ofReal_one, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg ρ.eigenvalue_nonneg
      ρ.hasSum_eigenvalues_eq_one.summable, ρ.hasSum_eigenvalues_eq_one.tsum_eq]
    simp

/-- The real mean of a measured random variable. As for Mathlib's Bochner integral,
physical use of this value requires integrability, expressed separately. -/
def measurementExpectation (P : POVM H Ω) (ρ : DensityOperator H)
    (f : Ω → ℝ) : ℝ :=
  ∫ x, f x ∂(bornMeasure P ρ)

/-- If an observable represents the scalar first moments, the integrable measurement mean
is exactly its real trace pairing in every density state. -/
theorem measurementExpectation_eq_real_expectation
    (P : POVM H Ω) (ρ : DensityOperator H) (f : Ω → ℝ) (A : Observable H)
    (hf : Integrable f (bornMeasure P ρ)) (hA : P.RepresentsFirstMoment f A) :
    measurementExpectation P ρ f = Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩ := by
  have hsum := ρ.hasSum_real_expectation A
  unfold measurementExpectation
  unfold bornMeasure at *
  rw [integral_sum_measure hf, ← hsum.tsum_eq]
  apply tsum_congr
  intro a
  rw [integral_smul_measure, ENNReal.toReal_ofReal (ρ.eigenvalue_nonneg a), smul_eq_mul, (hA _).2]

/-- The complex embedding of Born's probability is its defining trace. -/
theorem coe_bornProbability (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    ((bornProbability P ρ s hs : ℝ) : ℂ) = ρ.expectation (P.effect s) := by
  change (Complex.selfAdjointEquiv ⟨ρ.expectation (P.effect s),
    ρ.expectation_isSelfAdjoint_of_isSymmetric (P.pos s hs).isSelfAdjoint.isSymmetric⟩ : ℂ) = _
  exact Complex.coe_selfAdjointEquiv _

/-- The constructed measure agrees with Born's rule on each measurable event. -/
theorem bornMeasure_apply (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    bornMeasure P ρ s = (bornProbability P ρ s hs : ENNReal) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  change bornMeasure P ρ s =
    ENNReal.ofReal (Complex.selfAdjointEquiv ⟨ρ.expectation (P.effect s),
      ρ.expectation_isSelfAdjoint_of_isSymmetric (P.pos s hs).isSelfAdjoint.isSymmetric⟩)
  have hf : Integrable (s.indicator (1 : Ω → ℝ)) (bornMeasure P ρ) :=
    (integrable_const 1).indicator hs
  have h := measurementExpectation_eq_real_expectation P ρ
    (s.indicator (1 : Ω → ℝ)) ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩ hf (fun x => by
      refine ⟨(integrable_const 1).indicator hs, ?_⟩
      rw [integral_indicator_one hs, P.vectorMeasure_real_apply x s hs])
  change (∫ y, s.indicator (1 : Ω → ℝ) y ∂(bornMeasure P ρ)) = _ at h
  rw [integral_indicator_one hs] at h
  rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Every measurable event has Born probability at most one. -/
theorem bornProbability_le_one (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) : bornProbability P ρ s hs ≤ 1 := by
  have h : (bornProbability P ρ s hs : ENNReal) ≤ 1 := by
    rw [← bornMeasure_apply P ρ s hs, ← measure_univ (μ := bornMeasure P ρ)]
    exact measure_mono (Set.subset_univ s)
  exact_mod_cast h

/-- For a normalized vector, the Born measure is its scalar diagonal measure. -/
theorem bornMeasure_pure (P : POVM H Ω) (ψ : ↥(Metric.sphere (0 : H) 1)) :
    bornMeasure P (pure ψ) = P.vectorMeasure ψ.1 := by
  ext s hs
  rw [bornMeasure_apply P _ s hs, ← ENNReal.ofReal_coe_nnreal, P.vectorMeasure_apply ψ.1 s hs]
  apply congrArg ENNReal.ofReal
  apply Complex.ofReal_injective
  calc
    _ = (pure ψ).expectation (P.effect s) :=
      coe_bornProbability P (pure ψ) s hs
    _ = inner ℂ ψ.1 (P.effect s ψ.1) :=
      DensityOperator.expectation_pure ψ (P.effect s)
    _ = _ := (coe_diagonalExpectationValue_right
      (P.effect s) (P.pos s hs).isSelfAdjoint ψ.1).symm

/-- POVMs with equal measurable event operators give the same Born distribution. -/
theorem bornMeasure_eq_of_effect_eq (P Q : POVM H Ω) (ρ : DensityOperator H)
    (h : ∀ s, MeasurableSet s → P.effect s = Q.effect s) :
    bornMeasure P ρ = bornMeasure Q ρ := by
  ext s hs
  rw [bornMeasure_apply _ _ _ hs, bornMeasure_apply _ _ _ hs]
  apply congrArg (fun p : NNReal => (p : ENNReal))
  apply Subtype.ext
  apply Complex.ofReal_injective
  change ((bornProbability P ρ s hs : ℝ) : ℂ) =
    ((bornProbability Q ρ s hs : ℝ) : ℂ)
  rw [coe_bornProbability, coe_bornProbability, h s hs]

/-- Relabeling outcomes pushes the Born measure forward. -/
theorem bornMeasure_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g) :
    bornMeasure (P.map g hg) ρ = Measure.map g (bornMeasure P ρ) := by
  ext s hs
  rw [Measure.map_apply hg hs, bornMeasure_apply _ _ _ hs,
    bornMeasure_apply _ _ _ (hg hs)]
  apply congrArg (fun p : NNReal => (p : ENNReal))
  apply Subtype.ext
  apply Complex.ofReal_injective
  change ((bornProbability (P.map g hg) ρ s hs : ℝ) : ℂ) =
    ((bornProbability P ρ (g ⁻¹' s) (hg hs) : ℝ) : ℂ)
  rw [coe_bornProbability, coe_bornProbability, POVM.map_effect P g hg s hs]

/-- Relabeling outcomes commutes with the probabilistic mean. -/
theorem measurementExpectation_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g)
    (f : N → ℝ) (hf : StronglyMeasurable f) :
    measurementExpectation (P.map g hg) ρ f =
      measurementExpectation P ρ (f ∘ g) := by
  unfold measurementExpectation
  rw [bornMeasure_map P ρ g hg, integral_map_of_stronglyMeasurable hg hf]
  rfl

/-- Pure-state means are diagonal matrix elements of any represented first moment. -/
theorem measurementExpectation_pure (P : POVM H Ω) (ψ : ↥(Metric.sphere (0 : H) 1))
    (f : Ω → ℝ) (A : Observable H) (hA : P.RepresentsFirstMoment f A) :
    (measurementExpectation P (pure ψ) f : ℂ) = inner ℂ ψ.1 (A.1 ψ.1) := by
  rw [measurementExpectation, bornMeasure_pure P, (hA ψ.1).2,
    coe_diagonalExpectationValue_right]

end QuantumTheory
