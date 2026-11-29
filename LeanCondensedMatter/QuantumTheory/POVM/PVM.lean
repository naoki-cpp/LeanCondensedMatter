import LeanCondensedMatter.QuantumTheory.POVM.Basic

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

end PVM

end QuantumTheory
