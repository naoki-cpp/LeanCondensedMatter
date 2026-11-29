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
  have h := congrArg Complex.re
    (coe_diagonalExpectationValue_right (P.effect Set.univ)
      (P.pos Set.univ MeasurableSet.univ).isSelfAdjoint x)
  rw [P.effect_univ] at h
  simpa only [Complex.ofReal_re, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq] using h

instance vectorMeasure_isFiniteMeasure (P : POVM H M) (x : H) :
    IsFiniteMeasure (P.vectorMeasure x) :=
  ⟨by rw [P.vectorMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The empty event has zero effect. -/
@[simp]
theorem effect_empty (P : POVM H M) : P.effect ∅ = 0 := by
  apply ContinuousLinearMap.toLinearMap_injective
  apply (LinearMap.ext_inner_map _ _).mp
  intro x
  have h := P.vectorMeasure_apply x ∅ MeasurableSet.empty
  rw [measure_empty] at h
  have hz : diagonalExpectationValue (P.effect ∅) (P.pos ∅ MeasurableSet.empty).isSelfAdjoint x = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp h.symm)
      (diagonalExpectationValue_nonneg _ (P.pos ∅ MeasurableSet.empty) x)
  rw [← coe_diagonalExpectationValue _ (P.pos ∅ MeasurableSet.empty).isSelfAdjoint x, hz]
  simp

end POVM

end QuantumTheory
