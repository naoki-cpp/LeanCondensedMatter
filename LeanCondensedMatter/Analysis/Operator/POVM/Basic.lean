import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Positive and projection-valued measures

A single normalized POVM is defined on an arbitrary measurable outcome space. Scalar
diagonal measures express weak countable additivity. Discrete effects are singleton
effects; the countable strongly normalized family constructor lives in `DiscreteMeasure`.
A PVM is a POVM whose measurable event operators multiply by intersection.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M]

/-- A normalized family of scalar measures represented by complex-linear event maps.
Positivity and boundedness are consequences of the nonnegative diagonal pairings. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [MeasurableSpace M] where
  /-- The finite scalar measure induced by each Hilbert-space vector. -/
  vectorMeasure : H → Measure M
  vectorMeasure_univ : ∀ x, vectorMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2)
  /-- The complex-linear operator representing each measurable event. -/
  eventLinear : ∀ s : Set M, MeasurableSet s → H →ₗ[ℂ] H
  eventLinear_diagonal : ∀ s hs x,
    inner ℂ (eventLinear s hs x) x = Complex.ofReal ((vectorMeasure x).real s)

namespace POVM

private theorem eventLinear_positive (P : POVM H M) (s : Set M) (hs : MeasurableSet s) :
    (P.eventLinear s hs).IsPositive := by
  rw [LinearMap.isPositive_iff_complex]
  intro x
  rw [P.eventLinear_diagonal s hs x]
  exact ⟨by simp, ENNReal.toReal_nonneg⟩

/-- The bounded effect of a measurable event; nonmeasurable sets have zero effect. -/
def effect (P : POVM H M) (s : Set M) : H →L[ℂ] H := by
  classical
  exact if hs : MeasurableSet s then
    ⟨P.eventLinear s hs, (P.eventLinear_positive s hs).isSymmetric.continuous⟩ else 0

theorem effect_apply (P : POVM H M) (s : Set M) (hs : MeasurableSet s) (x : H) :
    P.effect s x = P.eventLinear s hs x := by
  classical
  simp only [effect, dite_eq_left hs]
  rfl

theorem effect_nonmeasurable (P : POVM H M) (s : Set M) (hs : ¬ MeasurableSet s) :
    P.effect s = 0 := by
  classical
  simp only [effect, dite_eq_right hs]

theorem pos (P : POVM H M) (s : Set M) (hs : MeasurableSet s) : (P.effect s).IsPositive := by
  classical
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, effect, dite_eq_left hs]
  exact P.eventLinear_positive s hs

theorem effect_diagonal (P : POVM H M) (x : H) (s : Set M) (hs : MeasurableSet s) :
    inner ℂ (P.effect s x) x = Complex.ofReal ((P.vectorMeasure x).real s) := by
  rw [P.effect_apply s hs, P.eventLinear_diagonal]

instance vectorMeasure_isFiniteMeasure (P : POVM H M) (x : H) :
    IsFiniteMeasure (P.vectorMeasure x) :=
  ⟨by rw [P.vectorMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem vectorMeasure_real_apply (P : POVM H M) (x : H) (s : Set M)
    (hs : MeasurableSet s) :
    (P.vectorMeasure x).real s = diagonalExpectationValue (P.effect s) (P.pos s hs).isSelfAdjoint x := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue, P.effect_diagonal x s hs]

theorem vectorMeasure_apply (P : POVM H M) (x : H) (s : Set M) (hs : MeasurableSet s) :
    P.vectorMeasure x s =
      ENNReal.ofReal (diagonalExpectationValue (P.effect s) (P.pos s hs).isSelfAdjoint x) := by
  rw [← P.vectorMeasure_real_apply x s hs, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem effect_univ (P : POVM H M) : P.effect Set.univ = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ (P.effect Set.univ x) x = inner ℂ x x
  rw [P.effect_diagonal x _ MeasurableSet.univ, measureReal_def, P.vectorMeasure_univ,
    ENNReal.toReal_ofReal (by positivity)]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
  exact inner_self_ofReal_re (𝕜 := ℂ) x

/-- The effect of an individual outcome, as a specialization of the event effect. -/
def E (P : POVM H M) (m : M) : H →L[ℂ] H :=
  P.effect {m}

theorem E_pos [MeasurableSingletonClass M] (P : POVM H M) (m : M) :
    (P.E m).IsPositive :=
  P.pos {m} (measurableSet_singleton m)

/-- The empty event has zero effect. -/
@[simp]
theorem effect_empty (P : POVM H M) : P.effect ∅ = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (inner_map_self_eq_zero _).mp
  intro x
  change inner ℂ (P.effect ∅ x) x = 0
  rw [P.effect_diagonal x ∅ MeasurableSet.empty]
  simp [measureReal_def]

/-- Relabel outcomes by a measurable function. Nonmeasurable events have zero effect. -/
def map {N : Type*} [MeasurableSpace N] (P : POVM H M)
    (g : M → N) (hg : Measurable g) : POVM H N where
  vectorMeasure := fun x => Measure.map g (P.vectorMeasure x)
  vectorMeasure_univ x := by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
    P.vectorMeasure_univ]
  eventLinear s hs := P.eventLinear (g ⁻¹' s) (hg hs)
  eventLinear_diagonal s hs x := by
    simp only [P.eventLinear_diagonal, measureReal_def, Measure.map_apply hg hs]

/-- The relabeled effect of a measurable event is its preimage effect. -/
theorem map_effect {N : Type*} [MeasurableSpace N] (P : POVM H M)
    (g : M → N) (hg : Measurable g) (s : Set N) (hs : MeasurableSet s) :
    (P.map g hg).effect s = P.effect (g ⁻¹' s) := by
  ext x
  rw [(P.map g hg).effect_apply s hs, P.effect_apply _ (hg hs)]
  rfl

/-- The diagonal singleton effects sum to the norm squared, by countable additivity. -/
theorem hasSum_inner_apply [Countable M] [MeasurableSingletonClass M] (P : POVM H M) (x : H) :
    HasSum (fun m => (inner ℂ x (P.E m x) : ℂ)) (inner ℂ x x) := by
  let μ := P.vectorMeasure x
  have hu : (∑' m : M, μ {m}) = μ Set.univ := by
    simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hfin : (∑' m : M, μ {m}) ≠ ∞ := hu.trans_ne (measure_ne_top μ _)
  have hr := ENNReal.hasSum_toReal hfin
  have hm : μ Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := P.vectorMeasure_univ x
  rw [← ENNReal.tsum_toReal_eq (fun m => measure_ne_top μ {m}), hu,
    hm, ENNReal.toReal_ofReal (by positivity)] at hr
  have hc := Complex.hasSum_ofReal.mpr hr
  have hnorm : Complex.ofReal (‖x‖ ^ 2) = inner ℂ x x := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
    exact inner_self_ofReal_re x
  rw [hnorm] at hc
  apply HasSum.congr_fun hc
  intro m
  change inner ℂ x (P.E m x) = Complex.ofReal ((P.vectorMeasure x).real {m})
  rw [P.vectorMeasure_real_apply x {m} (measurableSet_singleton m),
    coe_diagonalExpectationValue_right]
  rfl

/-- All effects are determined by the scalar vector measures. -/
theorem effect_eq_of_vectorMeasure_eq (P Q : POVM H M)
    (h : ∀ x, P.vectorMeasure x = Q.vectorMeasure x) (s : Set M) :
    P.effect s = Q.effect s := by
  classical
  by_cases hs : MeasurableSet s
  · apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map _ _).mp
    intro x
    change inner ℂ (P.effect s x) x = inner ℂ (Q.effect s x) x
    rw [P.effect_diagonal x s hs, Q.effect_diagonal x s hs, h x]
  · rw [P.effect_nonmeasurable s hs, Q.effect_nonmeasurable s hs]

end POVM

end

/-! ## Projection-valued measures -/

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M]

/-- A normalized projection-valued measure on an arbitrary measurable space. -/
structure PVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [MeasurableSpace M] extends POVM H M where
  effect_inter : ∀ s t, MeasurableSet s → MeasurableSet t →
    toPOVM.effect s * toPOVM.effect t = toPOVM.effect (s ∩ t)

namespace PVM

/-- The event effect of a sharp measurement. -/
abbrev effect (P : PVM H M) (s : Set M) : H →L[ℂ] H := P.toPOVM.effect s

/-- Relabeling a sharp measurement preserves the intersection identity. -/
def map {N : Type*} [MeasurableSpace N] (P : PVM H M)
    (g : M → N) (hg : Measurable g) : PVM H N where
  toPOVM := P.toPOVM.map g hg
  effect_inter s t hs ht := by
    rw [POVM.map_effect _ g hg s hs, POVM.map_effect _ g hg t ht,
      POVM.map_effect _ g hg _ (hs.inter ht), Set.preimage_inter]
    exact P.effect_inter _ _ (hg hs) (hg ht)

variable [MeasurableSingletonClass M]

/-- Each singleton effect is a projection. -/
theorem idempotent (P : PVM H M) (m : M) :
    P.toPOVM.E m * P.toPOVM.E m = P.toPOVM.E m := by
  simpa [POVM.E] using P.effect_inter {m} {m}
    (measurableSet_singleton m) (measurableSet_singleton m)

/-- Distinct singleton effects are orthogonal. -/
theorem orthogonal (P : PVM H M) (m n : M) (hmn : m ≠ n) :
    P.toPOVM.E m * P.toPOVM.E n = 0 := by
  simpa [POVM.E, Set.singleton_inter_eq_empty.mpr
    (show m ∉ ({n} : Set M) from hmn)] using P.effect_inter {m} {n}
    (measurableSet_singleton m) (measurableSet_singleton n)

end PVM

end
