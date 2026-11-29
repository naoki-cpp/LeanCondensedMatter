import LeanCondensedMatter.QuantumTheory.POVM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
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

/-- An event represented by a positive effect has its trace-pairing probability. -/
theorem densityMeasure_apply (ρ : DensityOperator H) (ν : H → Measure Ω)
    (s : Set Ω) (hs : MeasurableSet s) (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hν : ∀ x, ν x s = ENNReal.ofReal (diagonalExpectationValue T hT.isSelfAdjoint x)) :
    densityMeasure ρ ν s =
      ENNReal.ofReal (ρ.observableExpectation ⟨T, hT.isSelfAdjoint⟩) := by
  let A : Observable H := ⟨T, hT.isSelfAdjoint⟩
  let g : EigenvectorIndex ρ.op → ℝ := fun a =>
    a.1.1 * diagonalExpectationValue A.1 A.2
      (eigenvectorFamily ρ.spectralTraceClass.compact a)
  have hg : ∀ a, 0 ≤ g a := fun a => mul_nonneg (ρ.eigenvalue_nonneg a)
    (diagonalExpectationValue_nonneg T hT _)
  have hsum : HasSum g (ρ.observableExpectation A) :=
    ρ.isTraceClass.hasSum_real_trace_comp_right_eigenvector ρ.isSelfAdjoint A.1 A.2
      (by simpa only [DensityOperator.expectation_apply] using ρ.expectation_observable A)
  change densityMeasure ρ ν s = ENNReal.ofReal (ρ.observableExpectation A)
  rw [densityMeasure, Measure.sum_apply _ hs, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hg hsum.summable]
  apply tsum_congr
  intro a
  rw [Measure.smul_apply, smul_eq_mul, hν]
  exact (ENNReal.ofReal_mul (ρ.eigenvalue_nonneg a)).symm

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

/-- On measurable events the derived Born measure recovers the trace pairing. -/
theorem bornMeasure_apply (P : POVM H Ω) (ρ : DensityOperator H)
    (s : Set Ω) (hs : MeasurableSet s) :
    P.bornMeasure ρ s =
      ENNReal.ofReal (ρ.observableExpectation ⟨P.effect s, (P.pos s hs).isSelfAdjoint⟩) :=
  densityMeasure_apply ρ P.vectorMeasure s hs (P.effect s) (P.pos s hs)
    (fun x => P.vectorMeasure_apply x s hs)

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

/-- The Born measure is normalized. -/
instance bornMeasure_isProbabilityMeasure (P : POVM H Ω) (ρ : DensityOperator H) :
    IsProbabilityMeasure (P.bornMeasure ρ) :=
  densityMeasure_isProbabilityMeasure ρ P.vectorMeasure (fun x hx => by
    rw [P.vectorMeasure_univ, hx]; simp)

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

end POVM

end QuantumTheory
