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

/-- A strongly normalized family of orthogonal projections induces a general PVM. -/
def ofEffects (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) : PVM H M := by
  classical
  let P := POVM.ofEffects F hF hnorm
  refine { toPOVM := P, effect_inter := ?_ }
  intro s t _ _
  have hzero (m n : M) (hmn : m ≠ n) (x : H) : F m (F n x) = 0 := by
    change (F m * F n) x = 0
    rw [horth m n hmn]
    rfl
  have hterm (m : M) (x : H) :
      F m (P.effect t x) = t.indicator (fun n => F n x) m := by
    have hsum := (F m).hasSum ((hnorm x).summable.subtype (· ∈ t)).hasSum
    change F m (∑' n : t, F n x) = _
    rw [← hsum.tsum_eq]
    by_cases hm : m ∈ t
    · simp only [Set.indicator_apply, hm, if_true]
      rw [tsum_eq_single (⟨m, hm⟩ : t)]
      · exact congrArg (fun T : H →L[ℂ] H => T x) (hidem m)
      · intro n hn
        exact hzero m n (fun h => hn (Subtype.ext h.symm)) x
    · simp only [Set.indicator_apply, hm, if_false]
      have hz : ∀ n : t, F m (F n x) = 0 :=
        fun n => hzero m n (fun h => hm (h ▸ n.property)) x
      simp [hz]
  ext x
  change P.effect s (P.effect t x) = P.effect (s ∩ t) x
  calc
    _ = ∑' m : s, F m (P.effect t x) := rfl
    _ = ∑' m : s, t.indicator (fun n => F n x) m :=
      tsum_congr (fun m => hterm m x)
    _ = P.effect (s ∩ t) x := by
      change (∑' m : s, t.indicator (fun n => F n x) m) = ∑' m : s ∩ t, F m x
      rw [tsum_subtype, tsum_subtype]
      apply tsum_congr
      intro m
      by_cases hs : m ∈ s <;> by_cases ht : m ∈ t <;>
        simp [Set.indicator_apply, Set.mem_inter_iff, hs, ht]

@[simp]
theorem ofEffects_E (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) (m : M) :
    (ofEffects F hF hnorm hidem horth).toPOVM.E m = F m :=
  POVM.ofEffects_E F hF hnorm m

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
