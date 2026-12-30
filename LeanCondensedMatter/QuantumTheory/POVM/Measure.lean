import LeanCondensedMatter.Math.OperatorTheory.POVM.Moment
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
  Measure.sum fun a : EigenvectorIndex ρ.isTraceClass.isCompact =>
    ENNReal.ofReal a.1.1 • P.vectorMeasure (eigenvectorFamily ρ.isTraceClass.isCompact a)

/-- The Born measure is normalized. -/
instance bornMeasure_isProbabilityMeasure (P : POVM H Ω) (ρ : DensityOperator H) :
    IsProbabilityMeasure (bornMeasure P ρ) where
  measure_univ := by
    rw [bornMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, P.vectorMeasure_univ,
      (orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric).1, one_pow, ENNReal.ofReal_one, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos)
      ρ.hasSum_eigenvalues_eq_one.summable, ρ.hasSum_eigenvalues_eq_one.tsum_eq]
    simp

/-- The real mean of a measured random variable with finite absolute first moment. -/
def measurementExpectation (P : POVM H Ω) (ρ : DensityOperator H)
    (f : Ω → ℝ) (_hf : Integrable f (bornMeasure P ρ)) : ℝ :=
  ∫ x, f x ∂(bornMeasure P ρ)

/-- If an observable represents the scalar first moments, the integrable measurement mean
is exactly its real trace pairing in every density state. -/
theorem measurementExpectation_eq_real_expectation
    (P : POVM H Ω) (ρ : DensityOperator H) (f : Ω → ℝ) (A : Observable H)
    (hf : Integrable f (bornMeasure P ρ)) (hA : P.RepresentsFirstMoment f A) :
    measurementExpectation P ρ f hf = ρ.realExpectation A := by
  have hsum := ρ.hasSum_real_expectation A
  unfold measurementExpectation
  unfold bornMeasure at hf ⊢
  have hi (a : EigenvectorIndex ρ.isTraceClass.isCompact) :=
    hf.mono_measure (Measure.le_sum _ a)
  apply (hasSum_integral_measure hf).unique
  refine hsum.congr_fun ?_
  intro a
  obtain ⟨hfa, hval⟩ := hA (eigenvectorFamily ρ.isTraceClass.isCompact a)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (eigenvalue_nonneg_of_isPositive
    ρ.isTraceClass.isCompact ρ.pos a), smul_eq_mul, hval]

/-- The complex embedding of Born's probability is its defining trace. -/
theorem coe_bornProbability (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    ((bornProbability P ρ s hs : ℝ) : ℂ) = ρ.expectation (P.effect s) :=
  ρ.coe_realExpectation ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩

private theorem coe_bornMeasure_real (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    ((bornMeasure P ρ).real s : ℂ) = ρ.expectation (P.effect s) := by
  rw [← integral_indicator_one hs]
  have h := measurementExpectation_eq_real_expectation P ρ
    (s.indicator (1 : Ω → ℝ)) ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩
    ((integrable_const 1).indicator hs) (fun x => by
      refine ⟨(integrable_const 1).indicator hs, ?_⟩
      rw [integral_indicator_one hs, P.vectorMeasure_real_apply x s hs])
  exact (congrArg Complex.ofReal h).trans (ρ.coe_realExpectation _)

/-- The constructed measure agrees with Born's rule on each measurable event. -/
theorem bornMeasure_apply (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    bornMeasure P ρ s = (bornProbability P ρ s hs : ENNReal) := by
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal]
  apply congrArg ENNReal.ofReal
  apply Complex.ofReal_injective
  rw [coe_bornMeasure_real P ρ s hs, coe_bornProbability]

/-- Every measurable event has Born probability at most one. -/
theorem bornProbability_le_one (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) : bornProbability P ρ s hs ≤ 1 := by
  have h := prob_le_one (μ := bornMeasure P ρ) (s := s)
  rw [bornMeasure_apply P ρ s hs] at h
  exact_mod_cast h

/-- For a normalized vector, the Born measure is its scalar diagonal measure. -/
theorem bornMeasure_pure (P : POVM H Ω) (ψ : ↥(Metric.sphere (0 : H) 1)) :
    bornMeasure P (pure ψ) = P.vectorMeasure ψ.1 := by
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [coe_bornMeasure_real _ _ _ hs, DensityOperator.expectation_pure,
    P.vectorMeasure_real_apply ψ.1 s hs, coe_diagonalExpectationValue_right]

/-- Pure input states suffice to distinguish POVMs on a common outcome space. -/
theorem povm_eq_of_bornMeasure_pure_eq {P Q : POVM H Ω}
    (h : ∀ ψ, bornMeasure P (pure ψ) = bornMeasure Q (pure ψ)) : P = Q := by
  apply POVM.ext_effect
  intro s hs
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp fun x => ?_)
  change inner ℂ (P.effect s x) x = inner ℂ (Q.effect s x) x
  by_cases hx : x = 0
  · simp [hx]
  let r := (‖x‖ : ℂ)⁻¹
  have hr : r ≠ 0 := by simp [r, hx]
  have hu := h ⟨r • x, by simp [norm_smul, r, hx]⟩
  rw [bornMeasure_pure, bornMeasure_pure] at hu
  apply mul_left_cancel₀ (star_ne_zero.mpr hr)
  apply mul_left_cancel₀ hr
  simpa only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply] using
    (P.effect_diagonal (r • x) s hs).trans ((congrArg (fun μ : Measure Ω => (μ.real s : ℂ)) hu).trans
      (Q.effect_diagonal (r • x) s hs).symm)

/-- Relabeling outcomes pushes the Born measure forward. -/
theorem bornMeasure_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g) :
    bornMeasure (P.map g hg) ρ = Measure.map g (bornMeasure P ρ) := by
  unfold bornMeasure
  rw [Measure.map_sum hg.aemeasurable]
  exact congrArg Measure.sum (funext fun _ => (Measure.map_smul _ hg.aemeasurable).symm)

/-- Relabeling transports the finite absolute first moment in either direction. -/
theorem integrable_bornMeasure_map_iff {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g)
    (f : N → ℝ) (hf : StronglyMeasurable f) :
    Integrable f (bornMeasure (P.map g hg) ρ) ↔ Integrable (f ∘ g) (bornMeasure P ρ) := by
  rw [bornMeasure_map P ρ g hg]
  exact integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable

/-- Relabeling outcomes commutes with the probabilistic mean of an integrable quantity. -/
theorem measurementExpectation_map {N : Type*} [MeasurableSpace N] (P : POVM H Ω)
    (ρ : DensityOperator H) (g : Ω → N) (hg : Measurable g)
    (f : N → ℝ) (hf : StronglyMeasurable f) (hi : Integrable (f ∘ g) (bornMeasure P ρ)) :
    measurementExpectation (P.map g hg) ρ f ((integrable_bornMeasure_map_iff P ρ g hg f hf).mpr hi) =
      measurementExpectation P ρ (f ∘ g) hi := by
  have hmap := (integrable_bornMeasure_map_iff P ρ g hg f hf).mpr hi
  have hpush := (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mpr hi
  unfold measurementExpectation
  rw [bornMeasure_map P ρ g hg]
  exact integral_map_of_stronglyMeasurable hg hf

end QuantumTheory
