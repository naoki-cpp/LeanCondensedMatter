import LeanCondensedMatter.QuantumTheory.POVM.Expectation

/-!
# Projection-valued measures

A PVM is a general POVM whose measurable event operators multiply by intersection.
The discrete idempotent and orthogonal effects are consequences of this condition.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M]

/-- A normalized projection-valued measure on an arbitrary measurable space. -/
structure PVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [MeasurableSpace M] extends POVM H M where
  effect_inter : ∀ s t, MeasurableSet s → MeasurableSet t →
    effect s * effect t = effect (s ∩ t)

namespace PVM

variable [MeasurableSingletonClass M]

/-- Each singleton effect is a projection. -/
theorem idempotent (P : PVM H M) (m : M) :
    P.toPOVM.E m * P.toPOVM.E m = P.toPOVM.E m := by
  simpa [POVM.E] using P.effect_inter {m} {m}
    (measurableSet_singleton m) (measurableSet_singleton m)

/-- Distinct singleton effects are orthogonal. -/
theorem orthogonal (P : PVM H M) (m n : M) (hmn : m ≠ n) :
    P.toPOVM.E m * P.toPOVM.E n = 0 := by
  have h : ({m} : Set M) ∩ {n} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, rfl⟩
    exact hmn rfl
  simpa [POVM.E, h] using P.effect_inter {m} {n}
    (measurableSet_singleton m) (measurableSet_singleton n)

variable [Fintype M]

/-- Each finite PVM projection lies in the corresponding eigenspace of the first moment. -/
theorem firstMoment_mul_effect (P : PVM H M) (f : M → ℝ) (m : M) :
    P.toPOVM.firstMoment f * P.toPOVM.E m = (f m : ℂ) • P.toPOVM.E m := by
  classical
  rw [POVM.firstMoment, Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [Finset.sum_eq_single m]
  · rw [P.idempotent m]
  · intro n _ hn
    rw [P.orthogonal n m hn, smul_zero]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

end PVM

end QuantumTheory
