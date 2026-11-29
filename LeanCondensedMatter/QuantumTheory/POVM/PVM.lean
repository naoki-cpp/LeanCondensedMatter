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
    toPOVM.effect s * toPOVM.effect t = toPOVM.effect (s ∩ t)

namespace PVM

/-- The event effect of a sharp measurement. -/
abbrev effect (P : PVM H M) (s : Set M) : H →L[ℂ] H := P.toPOVM.effect s

/-- A strongly normalized family of orthogonal projections induces a general PVM. -/
def ofEffects (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) : PVM H M := by
  classical
  let P := POVM.ofEffects F hF hnorm
  refine { toPOVM := P, effect_inter := ?_ }
  intro s t hs ht
  have hzero (m n : M) (hmn : m ≠ n) (x : H) : F m (F n x) = 0 := by
    change (F m * F n) x = 0
    simp [horth m n hmn]
  have hterm (m : M) (x : H) :
      F m (P.effect t x) = t.indicator (fun n => F n x) m := by
    have hsum := (F m).hasSum ((hnorm x).summable.subtype (· ∈ t)).hasSum
    rw [show P.effect t x = ∑' n : t, F n x from POVM.ofEffects_effect_apply F hF hnorm t ht x]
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
    _ = ∑' m : s, F m (P.effect t x) := POVM.ofEffects_effect_apply F hF hnorm s hs _
    _ = ∑' m : s, t.indicator (fun n => F n x) m :=
      tsum_congr (fun m => hterm m x)
    _ = P.effect (s ∩ t) x := by
      rw [show P.effect (s ∩ t) x = ∑' m : s ∩ t, F m x from
        POVM.ofEffects_effect_apply F hF hnorm _ (hs.inter ht) x]
      rw [tsum_subtype s (fun m : M => t.indicator (fun n => F n x) m),
        tsum_subtype (s ∩ t) (fun m : M => F m x)]
      apply tsum_congr
      intro m
      by_cases hs : m ∈ s <;> by_cases ht : m ∈ t <;>
        simp [Set.indicator_apply, Set.mem_inter_iff, hs, ht]

@[simp]
theorem ofEffects_E [MeasurableSingletonClass M] (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) (m : M) :
    (ofEffects F hF hnorm hidem horth).toPOVM.E m = F m :=
  POVM.ofEffects_E F hF hnorm m

/-- Relabeling a sharp measurement preserves the intersection identity. -/
def map {N : Type*} [MeasurableSpace N] (P : PVM H M)
    (g : M → N) (hg : Measurable g) : PVM H N where
  toPOVM := P.toPOVM.map g hg
  effect_inter s t hs ht := by
    change (P.toPOVM.map g hg).effect s * (P.toPOVM.map g hg).effect t =
      (P.toPOVM.map g hg).effect (s ∩ t)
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

variable [Fintype M]

/-- Each finite PVM projection lies in the corresponding eigenspace of the first moment. -/
theorem firstMoment_mul_effect (P : PVM H M) (f : M → ℝ) (m : M) :
    (P.toPOVM.firstMoment f).1 * P.toPOVM.E m = (f m : ℂ) • P.toPOVM.E m := by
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
