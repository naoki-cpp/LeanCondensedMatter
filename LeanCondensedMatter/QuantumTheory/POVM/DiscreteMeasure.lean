import LeanCondensedMatter.QuantumTheory.POVM.Born
import LeanCondensedMatter.QuantumTheory.POVM.Measure
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Discrete measurements as measures

The Born PMF gives a probability measure on the outcome space. For finite outcomes,
the operator-valued event measure itself is obtained by summing effects over the event.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*}

namespace POVM

section Countable

variable [Countable M] [MeasurableSpace M]

/-- The existing discrete Born distribution regarded as a probability measure. -/
def bornMeasure (P : POVM H M) (ρ : DensityOperator H) : Measure M :=
  (bornPMF P ρ).toMeasure

/-- The mass of a measurable singleton is its Born probability. -/
theorem bornMeasure_singleton (P : POVM H M) (ρ : DensityOperator H)
    [MeasurableSingletonClass M] (m : M) :
    P.bornMeasure ρ {m} = (probNNReal P ρ m : ENNReal) := by
  rw [bornMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
    bornPMF_apply]

instance bornMeasure_isProbabilityMeasure (P : POVM H M) (ρ : DensityOperator H) :
    IsProbabilityMeasure (P.bornMeasure ρ) := by
  unfold bornMeasure
  infer_instance

end Countable

section Finite

variable [Fintype M]

/-- The effect of a set of finite measurement outcomes. -/
def eventEffect (P : POVM H M) (s : Set M) : H →L[ℂ] H := by
  classical
  exact ∑ m ∈ Finset.univ.filter (fun m => m ∈ s), P.E m

theorem eventEffect_isPositive (P : POVM H M) (s : Set M) :
    (P.eventEffect s).IsPositive := by
  classical
  unfold eventEffect
  exact ContinuousLinearMap.isPositive_sum _ (fun m _ => P.pos m)

variable [MeasurableSpace M]

/-- A finite discrete POVM induces a POVM on measurable sets. -/
def toMeasurePOVM (P : POVM H M) : MeasurePOVM H M where
  effect := P.eventEffect
  pos s _ := P.eventEffect_isPositive s
  effect_univ := by
    classical
    ext x
    have h := (P.hasSum_apply x).tsum_eq
    rw [tsum_fintype] at h
    simpa [eventEffect] using h
  vectorMeasure x := Measure.sum fun m =>
    ENNReal.ofReal (diagonalExpectationValue (P.E m) (P.pos m).isSelfAdjoint x) •
      Measure.dirac m
  vectorMeasure_apply x s hs := by
    classical
    let d : M → ℝ := fun m =>
      diagonalExpectationValue (P.E m) (P.pos m).isSelfAdjoint x
    have hd : ∀ m, 0 ≤ d m := fun m => diagonalExpectationValue_nonneg _ (P.pos m) x
    have hdiag : diagonalExpectationValue (P.eventEffect s)
        (P.eventEffect_isPositive s).isSelfAdjoint x =
        ∑ m ∈ Finset.univ.filter (fun m => m ∈ s), d m := by
      apply Complex.ofReal_injective
      simp [eventEffect, d, inner_sum]
    change (Measure.sum fun m => ENNReal.ofReal (d m) • Measure.dirac m) s =
      ENNReal.ofReal (diagonalExpectationValue (P.eventEffect s)
        (P.eventEffect_isPositive s).isSelfAdjoint x)
    rw [Measure.sum_apply _ hs, tsum_fintype, hdiag,
      ENNReal.ofReal_sum_of_nonneg (fun m _ => hd m), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hm : m ∈ s <;> simp [hm]

omit [MeasurableSpace M] in
/-- The effect of a single outcome is the original discrete effect. -/
theorem eventEffect_singleton (P : POVM H M) (m : M) :
    P.eventEffect {m} = P.E m := by
  classical
  simp [eventEffect, Finset.sum_filter]

/-- Both routes to the Born measure coincide on a finite discrete measurable space. -/
theorem toMeasurePOVM_bornMeasure (P : POVM H M) (ρ : DensityOperator H)
    [MeasurableSingletonClass M] :
    P.toMeasurePOVM.bornMeasure ρ = P.bornMeasure ρ := by
  apply Measure.ext_of_singleton
  intro m
  rw [MeasurePOVM.bornMeasure_apply _ _ _ (measurableSet_singleton m),
    P.bornMeasure_singleton ρ m]
  let A : Observable H :=
    ⟨P.toMeasurePOVM.effect {m}, (P.toMeasurePOVM.pos _ (measurableSet_singleton m)).isSelfAdjoint⟩
  have h : ρ.observableExpectation A = (probNNReal P ρ m : ℝ) := by
    apply Complex.ofReal_injective
    calc
      _ = ρ.expectation A.1 := (ρ.expectation_observable A).symm
      _ = ρ.expectation (P.E m) :=
        congrArg (fun T : H →L[ℂ] H => ρ.expectation T) (P.eventEffect_singleton m)
      _ = _ := ρ.expectation_effect_eq_probNNReal P m
  change ENNReal.ofReal (ρ.observableExpectation A) = _
  rw [h]
  simp

end Finite

end POVM

end QuantumTheory
