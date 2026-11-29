import LeanCondensedMatter.QuantumTheory.DensityOperator.ObservableExpectation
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

/-- A normalized positive operator-valued measure on an arbitrary measurable space. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [MeasurableSpace M] where
  effect : Set M → H →L[ℂ] H
  pos : ∀ s, MeasurableSet s → (effect s).IsPositive
  effect_nonmeasurable : ∀ s, ¬ MeasurableSet s → effect s = 0
  effect_univ : effect Set.univ = ContinuousLinearMap.id ℂ H
  vectorMeasure : H → Measure M
  vectorMeasure_apply : ∀ x s (hs : MeasurableSet s),
    vectorMeasure x s =
      ENNReal.ofReal (diagonalExpectationValue (effect s) (pos s hs).isSelfAdjoint x)

namespace POVM

/-- The effect of an individual outcome, as a specialization of the event effect. -/
def E (P : POVM H M) (m : M) : H →L[ℂ] H :=
  P.effect {m}

theorem E_pos [MeasurableSingletonClass M] (P : POVM H M) (m : M) :
    (P.E m).IsPositive :=
  P.pos {m} (measurableSet_singleton m)

/-- All diagonal measures have finite mass equal to the squared vector norm. -/
theorem vectorMeasure_univ (P : POVM H M) (x : H) :
    P.vectorMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [P.vectorMeasure_apply x Set.univ MeasurableSet.univ]
  apply congrArg ENNReal.ofReal
  calc
    _ = (inner ℂ x (P.effect Set.univ x)).re := congrArg Complex.re
      (coe_diagonalExpectationValue_right _ (P.pos _ MeasurableSet.univ).isSelfAdjoint x)
    _ = _ := by rw [P.effect_univ]; exact inner_self_eq_norm_sq (𝕜 := ℂ) x

instance vectorMeasure_isFiniteMeasure (P : POVM H M) (x : H) :
    IsFiniteMeasure (P.vectorMeasure x) :=
  ⟨by rw [P.vectorMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The empty event has zero effect. -/
@[simp]
theorem effect_empty (P : POVM H M) : P.effect ∅ = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (inner_map_self_eq_zero _).mp
  intro x
  have h := P.vectorMeasure_apply x ∅ MeasurableSet.empty
  rw [measure_empty] at h
  have hz : diagonalExpectationValue (P.effect ∅) (P.pos ∅ MeasurableSet.empty).isSelfAdjoint x = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp h.symm)
      (diagonalExpectationValue_nonneg _ (P.pos ∅ MeasurableSet.empty) x)
  change inner ℂ (P.effect ∅ x) x = 0
  rw [← coe_diagonalExpectationValue _ (P.pos ∅ MeasurableSet.empty).isSelfAdjoint x, hz,
    Complex.ofReal_zero]

/-- Relabel outcomes by a measurable function. Nonmeasurable events have zero effect. -/
def map {N : Type*} [MeasurableSpace N] (P : POVM H M)
    (g : M → N) (hg : Measurable g) : POVM H N := by
  classical
  refine {
    effect := fun s => if MeasurableSet s then P.effect (g ⁻¹' s) else 0
    pos := ?_
    effect_nonmeasurable := fun s hs => ite_eq_right hs
    effect_univ := ?_
    vectorMeasure := fun x => Measure.map g (P.vectorMeasure x)
    vectorMeasure_apply := ?_ }
  · intro s hs
    simpa only [ite_eq_left hs] using P.pos (g ⁻¹' s) (hg hs)
  · simp [P.effect_univ]
  · intro x s hs
    rw [Measure.map_apply hg hs, P.vectorMeasure_apply x _ (hg hs)]
    apply congrArg ENNReal.ofReal
    apply Complex.ofReal_injective
    simp only [coe_diagonalExpectationValue_right, ite_eq_left hs]

/-- The relabeled effect of a measurable event is its preimage effect. -/
theorem map_effect {N : Type*} [MeasurableSpace N] (P : POVM H M)
    (g : M → N) (hg : Measurable g) (s : Set N) (hs : MeasurableSet s) :
    (P.map g hg).effect s = P.effect (g ⁻¹' s) := by
  classical
  exact ite_eq_left hs

end POVM

end QuantumTheory
