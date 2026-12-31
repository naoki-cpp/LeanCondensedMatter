import LeanCondensedMatter.Math.OperatorTheory.POVM.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import LeanCondensedMatter.Math.RingTheory.Idempotents.WeightedSum

/-!
# First moments of positive operator-valued measures

The scalar diagonal integrals characterize a bounded self-adjoint first moment uniquely.
Finite outcome spaces admit the weighted effect sum as a representation.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal CompactlySupported

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace POVM

/-- A bounded self-adjoint operator represents the first moment when its diagonal matrix elements
agree with the scalar spectral integrals for all vectors. This is an explicit representation
condition, not an assumed existence theorem. -/
def RepresentsFirstMoment (P : POVM H Ω) (f : Ω → ℝ) (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : Prop :=
  ∀ x : H, ∃ _ : Integrable f (P.vectorMeasure x),
    (∫ y, f y ∂P.vectorMeasure x) = diagonalExpectationValue A.1 A.2 x

/-- A represented first moment is uniquely determined by the scalar integrals. -/
theorem RepresentsFirstMoment.unique {P : POVM H Ω} {f : Ω → ℝ} {A B : { T : H →L[ℂ] H // IsSelfAdjoint T }}
    (hA : P.RepresentsFirstMoment f A) (hB : P.RepresentsFirstMoment f B) : A = B := by
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  obtain ⟨hi, ha⟩ := hA x
  obtain ⟨_, hb⟩ := hB x
  change inner ℂ (A.1 x) x = inner ℂ (B.1 x) x
  rw [← coe_diagonalExpectationValue A.1 A.2 x,
    ← coe_diagonalExpectationValue B.1 B.2 x, ← ha, hb]

/-- Measurable relabeling transports both integrability and the represented first moment. -/
theorem RepresentsFirstMoment.map_iff {N : Type*} [MeasurableSpace N]
    {P : POVM H Ω} {g : Ω → N} (hg : Measurable g) {f : N → ℝ}
    (hf : StronglyMeasurable f) {A : { T : H →L[ℂ] H // IsSelfAdjoint T }} :
    (P.map g hg).RepresentsFirstMoment f A ↔ P.RepresentsFirstMoment (f ∘ g) A := by
  constructor
  · intro h x
    obtain ⟨hi, hval⟩ := h x
    have hmap : Integrable f (Measure.map g (P.vectorMeasure x)) := hi
    have hcomp := (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mp hmap
    refine ⟨hcomp, ?_⟩
    exact (integral_map hg.aemeasurable hf.aestronglyMeasurable).symm.trans hval
  · intro h x
    obtain ⟨hi, hval⟩ := h x
    have hmap := (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mpr hi
    refine ⟨hmap, ?_⟩
    exact (integral_map hg.aemeasurable hf.aestronglyMeasurable).trans hval

/-- POVMs with regular scalar measures agree if compactly supported
continuous test functions have common first-moment representations. -/
theorem eq_of_common_firstMoments
    [TopologicalSpace Ω] [T2Space Ω] [LocallyCompactSpace Ω] [BorelSpace Ω]
    (P Q : POVM H Ω)
    (hP : ∀ x, (P.vectorMeasure x).Regular)
    (hQ : ∀ x, (Q.vectorMeasure x).Regular)
    (A : C_c(Ω, ℝ) → { T : H →L[ℂ] H // IsSelfAdjoint T })
    (hPA : ∀ f : C_c(Ω, ℝ), P.RepresentsFirstMoment (fun t => f t) (A f))
    (hQA : ∀ f : C_c(Ω, ℝ), Q.RepresentsFirstMoment (fun t => f t) (A f)) : P = Q := by
  apply POVM.ext
  intro x
  letI := hP x
  letI := hQ x
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨hiP, hPval⟩ := hPA f x
  obtain ⟨hiQ, hQval⟩ := hQA f x
  exact hPval.trans hQval.symm

variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

/-- The first moment of a real-valued finite measurement is a bounded observable. -/
def firstMoment (P : POVM H M) (f : M → ℝ) : { T : H →L[ℂ] H // IsSelfAdjoint T } :=
  ⟨∑ m, (f m : ℂ) • P.E m, by
    rw [isSelfAdjoint_iff, star_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hm : IsSelfAdjoint (P.E m) :=
      (P.pos {m} (measurableSet_singleton m)).isSelfAdjoint
    rw [star_smul, hm.star_eq]
    simp⟩

/-- The finite weighted effect sum represents the general scalar integral. -/
theorem firstMoment_represents (P : POVM H M) (f : M → ℝ) :
    P.RepresentsFirstMoment f (P.firstMoment f) := by
  classical
  intro x
  refine ⟨Integrable.of_finite, ?_⟩
  apply Complex.ofReal_injective
  rw [integral_fintype Integrable.of_finite, coe_diagonalExpectationValue_right]
  simp only [smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, firstMoment,
    sum_apply, smul_apply, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro m _
  rw [P.vectorMeasure_real_apply x {m} (measurableSet_singleton m),
    coe_diagonalExpectationValue_right, mul_comm]
  rfl

end POVM

variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace PVM

/-- Each finite PVM projection lies in the corresponding eigenspace of the first moment. -/
theorem firstMoment_mul_effect (P : PVM H M) (f : M → ℝ) (m : M) :
    (P.toPOVM.firstMoment f).1 * P.toPOVM.E m = (f m : ℂ) • P.toPOVM.E m :=
  Algebra.sum_smul_mul_of_orthogonalIdempotents _ P.orthogonalIdempotents (fun n => (f n : ℂ)) m

end PVM
