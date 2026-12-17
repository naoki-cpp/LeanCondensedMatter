import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Lean.Elab.Tactic.Omega

set_option linter.style.header false

/-!
# Order of blocks in flattened lists

Generic lemmas for comparing `idxOf` positions in a duplicate-free `List.flatMap`. These isolate
list-index bookkeeping from the diagrammatic mixed-event order arguments that use it.
-/

namespace List

/-- In a list sorted by an antisymmetric relation, the index order of two
distinct members is equivalent to the underlying relation. -/
theorem Pairwise.idxOf_lt_iff_of_ne {α : Type*} [DecidableEq α]
    {r : α → α → Prop} [Std.Antisymm r] {l : List α}
    (hs : l.Pairwise r) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    l.idxOf a < l.idxOf b ↔ r a b := by
  have hrel {x y : α} (hx : x ∈ l) (hy : y ∈ l)
      (h : l.idxOf x < l.idxOf y) : r x y := by
    have hp : (⟨l.idxOf x, List.idxOf_lt_length_of_mem hx⟩ : Fin l.length) <
        ⟨l.idxOf y, List.idxOf_lt_length_of_mem hy⟩ := h
    simpa only [List.idxOf_get] using hs.rel_get_of_lt hp
  refine ⟨hrel (x := a) (y := b) ha hb, fun h => ?_⟩
  by_contra hn
  have hne : l.idxOf a ≠ l.idxOf b :=
    fun heq => hab ((List.idxOf_inj ha).mp heq)
  have hgt : l.idxOf b < l.idxOf a := by omega
  exact hab (Std.Antisymm.antisymm (r := r) a b h (hrel (x := b) (y := a) hb ha hgt))

/-- Inside one block of a duplicate-free flattened list, global order is exactly local block order. -/
theorem idxOf_flatMap_block_lt_iff
    {α β : Type*} [DecidableEq β] (f : α → List β)
    (events : List α) (event : α) (x y : β)
    (hNodup : (events.flatMap f).Nodup)
    (hEvent : event ∈ events) (hx : x ∈ f event) (hy : y ∈ f event) :
    (events.flatMap f).idxOf x < (events.flatMap f).idxOf y ↔
      (f event).idxOf x < (f event).idxOf y := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hEvent
  let before := (events.take i).flatMap f
  let after := (events.drop (i + 1)).flatMap f
  have hcut : events.flatMap f = before ++ (f event ++ after) := by
    dsimp only [before, after]
    rw [← List.flatMap_cons, ← List.flatMap_append, ← he,
      ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [hcut] at hNodup ⊢
  have houtside {z} (hz : z ∈ f event) : z ∉ before :=
    fun hp => (List.disjoint_left.mp hNodup.disjoint) hp (List.mem_append_left _ hz)
  rw [List.idxOf_append_of_notMem (houtside hx), List.idxOf_append_of_notMem (houtside hy),
    List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy, Nat.add_lt_add_iff_left]

/-- If one event occurs before another in an event list, every element in the first block
occurs before every element in the second block of the duplicate-free flattened list.
The event list itself need not be duplicate-free (e.g. it may repeat empty blocks). -/
theorem idxOf_flatMap_lt_of_idxOf_lt
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → List β) (events : List α) (a b : α) (x y : β)
    (hFlatNodup : (events.flatMap f).Nodup)
    (ha : a ∈ events) (hb : b ∈ events) (hx : x ∈ f a) (hy : y ∈ f b)
    (hab : events.idxOf a < events.idxOf b) :
    (events.flatMap f).idxOf x < (events.flatMap f).idxOf y := by
  let i := events.idxOf b
  have haBefore : a ∈ events.take i := by
    have haLength := List.idxOf_lt_length_of_mem ha
    exact List.mem_take_iff_getElem.mpr ⟨events.idxOf a, by omega, List.idxOf_get _⟩
  have hbSuffix : b ∈ events.drop i :=
    List.mem_drop_iff_getElem.mpr
      ⟨0, by simpa only [Nat.zero_add, i] using List.idxOf_lt_length_of_mem hb,
        by simp only [Nat.add_zero]; exact List.idxOf_get _⟩
  let before := (events.take i).flatMap f
  let after := (events.drop i).flatMap f
  have hcut : events.flatMap f = before ++ after := by
    dsimp only [before, after]
    rw [← List.flatMap_append, List.take_append_drop]
  have hxPrefix : x ∈ before := List.mem_flatMap.mpr ⟨a, haBefore, hx⟩
  have hySuffix : y ∈ after := List.mem_flatMap.mpr ⟨b, hbSuffix, hy⟩
  rw [hcut] at hFlatNodup ⊢
  have hyOutside : y ∉ before := fun h => (List.disjoint_left.mp hFlatNodup.disjoint) h hySuffix
  rw [List.idxOf_append_of_mem hxPrefix, List.idxOf_append_of_notMem hyOutside]
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hxPrefix) (Nat.le_add_right _ _)

/-- For distinct event blocks, global flattened order is exactly event order.
The same lemma applies to arbitrary nonuniform block lengths. -/
theorem idxOf_flatMap_lt_iff_idxOf_lt
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → List β) (events : List α) (a b : α) (x y : β)
    (hFlatNodup : (events.flatMap f).Nodup)
    (ha : a ∈ events) (hb : b ∈ events) (hx : x ∈ f a) (hy : y ∈ f b)
    (hab : a ≠ b) :
    (events.flatMap f).idxOf x < (events.flatMap f).idxOf y ↔
      events.idxOf a < events.idxOf b := by
  constructor
  · intro h
    have hne : events.idxOf a ≠ events.idxOf b :=
      fun heq => hab ((List.idxOf_inj ha).mp heq)
    by_contra hnot
    have hreverse := idxOf_flatMap_lt_of_idxOf_lt f events b a y x
      hFlatNodup hb ha hy hx (show events.idxOf b < events.idxOf a by omega)
    omega
  · exact idxOf_flatMap_lt_of_idxOf_lt f events a b x y hFlatNodup ha hb hx hy

/-- In a duplicate-free flattened list, two elements of one block have the same order relation to an
element outside that block. -/
theorem idxOf_flatMap_block_lt_uniform
    {α β : Type*} [DecidableEq β] (f : α → List β)
    (events : List α) (event : α) (x y z : β)
    (hNodup : (events.flatMap f).Nodup)
    (hEvent : event ∈ events) (hx : x ∈ f event) (hy : y ∈ f event)
    (hz : z ∈ events.flatMap f) (hzOutside : z ∉ f event) :
    ((events.flatMap f).idxOf x < (events.flatMap f).idxOf z) =
      ((events.flatMap f).idxOf y < (events.flatMap f).idxOf z) := by
  classical
  obtain ⟨other, hOther, hzOther⟩ := List.mem_flatMap.mp hz
  have heventNe : event ≠ other := by
    intro heq
    subst other
    exact hzOutside hzOther
  rw [idxOf_flatMap_lt_iff_idxOf_lt f events event other x z hNodup hEvent hOther hx hzOther heventNe,
      idxOf_flatMap_lt_iff_idxOf_lt f events event other y z hNodup hEvent hOther hy hzOther heventNe]

end List
