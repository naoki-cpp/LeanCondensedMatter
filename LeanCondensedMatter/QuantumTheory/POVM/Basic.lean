import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Positive operator-valued measures

A single normalized POVM is defined on an arbitrary measurable outcome space. Scalar
diagonal measures express weak countable additivity. Discrete effects are singleton
effects; the countable strongly normalized family constructor lives in `DiscreteMeasure`.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M]

/-- A normalized family of scalar measures represented by complex-linear event maps.
Positivity and boundedness are consequences of the nonnegative diagonal pairings. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [MeasurableSpace M] where
  vectorMeasure : H → Measure M
  vectorMeasure_univ : ∀ x, vectorMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2)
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

end POVM

end QuantumTheory
