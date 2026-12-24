import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic

set_option linter.style.header false

/-!
# Stable order of two finite event families

Sort by decreasing timestamp, retaining the input order within a tie, left family first.
Neither the cardinalities nor the linearly ordered timestamp type require a physical model.
-/

namespace Combinatorics

variable {α : Type*}

/-- Canonical left-first rank used to resolve equal-time ties. -/
def eventRank {m n : ℕ}
    (event : (Fin m ⊕ Fin n)) : ℕ :=
  ((finSumFinEquiv : (Fin m ⊕ Fin n) ≃ Fin (m + n)) event).val

/-- A descending timestamp with an ascending tie breaker. -/
def eventKey {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α)
    (a : (Fin m ⊕ Fin n)) : OrderDual α ×ₗ ℕ :=
  toLex (OrderDual.toDual (Sum.elim leftTime σ a),
    eventRank a)

theorem eventKey_injective {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    Function.Injective (eventKey leftTime σ) := by
  intro a b h
  exact finSumFinEquiv.injective (Fin.ext (congrArg (fun k : OrderDual α ×ₗ ℕ => (ofLex k).2) h))

variable [LinearOrder α]

/-- Event precedence is the pullback of Mathlib's lexicographic order,
with descending time and ascending canonical rank. -/
def eventPrecedes {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α)
    (a b : (Fin m ⊕ Fin n)) : Prop :=
  eventKey leftTime σ a ≤ eventKey leftTime σ b

theorem eventPrecedes_iff {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α)
    (a b : (Fin m ⊕ Fin n)) :
    eventPrecedes leftTime σ a b ↔
      Sum.elim leftTime σ b <
        Sum.elim leftTime σ a ∨
      (Sum.elim leftTime σ a =
        Sum.elim leftTime σ b ∧
        eventRank a ≤ eventRank b) := by
  simp [eventPrecedes, eventKey,
    Prod.Lex.toLex_le_toLex]

theorem eventPrecedes_iff_of_rank {m n : ℕ}
    (times : Fin m → α) (σ : Fin n → α) (a b : Fin m ⊕ Fin n)
    (h : eventRank a ≤ eventRank b) :
    eventPrecedes times σ a b ↔
      ¬ Sum.elim times σ a < Sum.elim times σ b := by
  rw [eventPrecedes_iff, and_iff_left h, not_lt,
    le_iff_lt_or_eq, eq_comm]

instance {m n : ℕ} (leftTime : Fin m → α) (σ : Fin n → α) :
    Std.Total (eventPrecedes leftTime σ) :=
  ⟨fun a b => le_total (eventKey leftTime σ a)
    (eventKey leftTime σ b)⟩

instance {m n : ℕ} (leftTime : Fin m → α) (σ : Fin n → α) :
    IsTrans (Fin m ⊕ Fin n) (eventPrecedes leftTime σ) :=
  ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩

instance {m n : ℕ} (leftTime : Fin m → α) (σ : Fin n → α) :
    Std.Antisymm (eventPrecedes leftTime σ) :=
  ⟨fun _ _ hab hba => eventKey_injective leftTime σ (le_antisymm hab hba)⟩

private def canonicalEvents (m n : ℕ) :
    List (Fin m ⊕ Fin n) :=
  List.ofFn fun p : Fin (m + n) =>
    (finSumFinEquiv :
      (Fin m ⊕ Fin n) ≃ Fin (m + n)).symm p

/-- Events from two finite families sorted by decreasing time.
Equal-time events use the fixed flattened left-first rank. -/
noncomputable def stableEventOrder {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    List (Fin m ⊕ Fin n) := by
  classical
  exact List.insertionSort
    (eventPrecedes leftTime σ)
    (canonicalEvents m n)

-- Weak descent suffices: ties on the right already follow canonical rank order.
open Classical in
theorem stableEventOrder_of_antitone {m n : ℕ}
    (times : Fin m → α) (σ : Fin n → α) (hσ : Antitone σ) :
    stableEventOrder times σ =
      (List.ofFn Sum.inl).foldr
        (List.orderedInsert (eventPrecedes times σ))
        (List.ofFn Sum.inr) := by
  have hs : (List.ofFn Sum.inr).Pairwise (eventPrecedes times σ) :=
    List.pairwise_ofFn.mpr fun _ _ hij =>
      (eventPrecedes_iff_of_rank times σ _ _
        (Nat.add_le_add_left hij.le _)).2 (not_lt.mpr (hσ hij.le))
  rw [stableEventOrder, canonicalEvents, List.ofFn_add]
  change List.insertionSort (eventPrecedes times σ)
    ((List.ofFn fun e : Fin m => finSumFinEquiv.symm (Fin.castAdd n e)) ++ _) = _
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    List.insertionSort, List.foldr_append]
  rw [← List.insertionSort, hs.insertionSort_eq]

/-- For two left events and no right events, only a strict time reversal swaps the slots. -/
theorem stableEventOrder_two_zero (t : Fin 2 → α) (σ : Fin 0 → α) :
    stableEventOrder t σ =
      if t 0 < t 1 then [Sum.inl 1, Sum.inl 0] else [Sum.inl 0, Sum.inl 1] := by
  classical
  have hrel : eventPrecedes t σ (Sum.inl 0) (Sum.inl 1) ↔ ¬ t 0 < t 1 :=
    eventPrecedes_iff_of_rank t σ _ _ (by decide)
  rw [stableEventOrder_of_antitone _ σ (fun i => i.elim0)]
  change List.orderedInsert (eventPrecedes t σ) (.inl 0) [.inl 1] = _
  by_cases h : t 0 < t 1 <;> simp [hrel, h]

private theorem stableEventOrder_length {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    (stableEventOrder leftTime σ).length = m + n := by
  rw [stableEventOrder, List.length_insertionSort,
    canonicalEvents, List.length_ofFn]

/-- Stable mixed ordering contains no duplicate events. -/
theorem stableEventOrder_nodup {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    (stableEventOrder leftTime σ).Nodup := by
  classical
  unfold stableEventOrder canonicalEvents
  exact (List.perm_insertionSort _ _).nodup_iff.mpr
    (List.nodup_ofFn_ofInjective finSumFinEquiv.symm.injective)

/-- Stable mixed ordering contains every event. -/
theorem stableEventOrder_all_mem {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    ∀ event : (Fin m ⊕ Fin n),
      event ∈ stableEventOrder leftTime σ := by
  intro event
  rw [stableEventOrder, List.mem_insertionSort,
    canonicalEvents, List.mem_ofFn]
  exact ⟨finSumFinEquiv event, finSumFinEquiv.symm_apply_apply event⟩

/-- Stable mixed ordering is pairwise sorted. -/
theorem stableEventOrder_pairwise {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    (stableEventOrder leftTime σ).Pairwise
      (eventPrecedes leftTime σ) := by
  classical
  exact List.pairwise_insertionSort _ _

/-- The stable time ordering of the events, independent of their local leg counts. -/
noncomputable def stableEventEquiv {m n : ℕ}
    (leftTime : Fin m → α) (σ : Fin n → α) :
    Fin (m + n) ≃ (Fin m ⊕ Fin n) :=
  let events := stableEventOrder leftTime σ
  let e := List.Nodup.getEquivOfForallMemList events
    (stableEventOrder_nodup leftTime σ)
    (stableEventOrder_all_mem leftTime σ)
  (finCongr (stableEventOrder_length leftTime σ).symm).trans e

theorem ofFn_stableEventEquiv {m n : ℕ}
    (times : Fin m → α) (σ : Fin n → α) :
    List.ofFn (stableEventEquiv times σ) =
      stableEventOrder times σ :=
  (List.ofFn_congr (stableEventOrder_length times σ) _).symm.trans
    (List.ofFn_get _)

/-- Scalar products over the sorted mixed events are independent of their order. -/
theorem prod_stableEventOrder {R : Type*} [CommMonoid R]
    {m n : ℕ} (leftTime : Fin m → α) (σ : Fin n → α)
    (a : (Fin m ⊕ Fin n) → R) :
    ((stableEventOrder leftTime σ).map a).prod =
      ∏ e : (Fin m ⊕ Fin n), a e := by
  rw [← ofFn_stableEventEquiv, List.map_ofFn, Fin.prod_ofFn]
  exact Equiv.prod_comp (stableEventEquiv leftTime σ) a

/-- Expanding time-local contiguous blocks commutes with stable event
ordering. The source event type and block lengths are arbitrary: the owner
map must preserve the canonical rank order, and each block retains its own
canonical order. No parity or interaction-arity assumption is used. -/
theorem stableEventOrder_eq_flatMap_of_monotone
    {ι : Type*} {m n : ℕ} (leftTime : Fin m → α) (σ : Fin n → α)
    (time : ι → α) (rank : ι → ℕ) (hrank : Function.Injective rank)
    (events : List ι) (hn : events.Nodup) (hall : ∀ a, a ∈ events)
    (hs : events.Pairwise (fun a b =>
      time b < time a ∨ (time a = time b ∧ rank a ≤ rank b)))
    (owner : (Fin m ⊕ Fin n) → ι)
    (block : ι → List (Fin m ⊕ Fin n))
    (hmem : ∀ a x, x ∈ block a ↔ owner x = a)
    (htime : ∀ x, Sum.elim leftTime σ x = time (owner x))
    (hmono : ∀ x y, eventRank x ≤ eventRank y →
      rank (owner x) ≤ rank (owner y))
    (hwithin : ∀ a, (block a).Pairwise (fun x y =>
      eventRank x < eventRank y)) :
    stableEventOrder leftTime σ = events.flatMap block := by
  -- Strict key order simultaneously rules out duplicates and puts the legs in stable order.
  let key := eventKey leftTime σ
  have hstrict : (events.flatMap block).Pairwise (fun x y => key x < key y) := by
    simp only [key, eventKey, Prod.Lex.toLex_lt_toLex, htime]
    refine List.pairwise_flatMap.mpr
      ⟨fun a _ => (hwithin a).imp_of_mem fun hx hy hxy => ?_,
        List.Pairwise.imp₂ (fun a b hab hne x hx y hy => ?_) hs hn⟩
    · exact Or.inr ⟨by rw [(hmem a _).1 hx, (hmem a _).1 hy], hxy⟩
    · rw [(hmem a _).1 hx, (hmem b _).1 hy]
      refine hab.imp_right fun ⟨heq, hle⟩ => ⟨heq, lt_of_not_ge fun hyx => ?_⟩
      have h := hmono y x hyx
      rw [(hmem b _).1 hy, (hmem a _).1 hx] at h
      exact hne (hrank (le_antisymm hle h))
  have hn' : (events.flatMap block).Nodup :=
    hstrict.imp fun h heq => (ne_of_lt h) (congrArg key heq)
  apply List.Perm.eq_of_pairwise' (stableEventOrder_pairwise leftTime σ)
    (hstrict.imp fun h => h.le)
  apply (List.perm_ext_iff_of_nodup (stableEventOrder_nodup leftTime σ) hn').2
  exact fun x => iff_of_true (stableEventOrder_all_mem leftTime σ x)
    (List.mem_flatMap.mpr ⟨owner x, hall _, (hmem _ _).2 rfl⟩)

/-- Expand a source event into its elementary slots in input order; a right-hand
event remains a single event. Sources without slots expand to the empty word. -/
def sourceEventBlock {m k n : ℕ} (owner : Fin m → Fin k) :
    Fin k ⊕ Fin n → List (Fin m ⊕ Fin n)
  | .inl a => ((List.finRange m).filter (fun i => owner i = a)).map Sum.inl
  | .inr v => [.inr v]

/-- Stable ordering commutes with expanding contiguous time-local sources.
Their slot-to-source map is monotone, so equal-time source, leg and right-hand
event ties all keep the original left-first convention. -/
theorem stableEventOrder_expandSourceEvent {m k n : ℕ}
    (owner : Fin m → Fin k) (hmono : Monotone owner)
    (time : Fin k → α) (σ : Fin n → α) :
    stableEventOrder (time ∘ owner) σ =
      (stableEventOrder time σ).flatMap (sourceEventBlock owner) := by
  apply stableEventOrder_eq_flatMap_of_monotone (time ∘ owner) σ (Sum.elim time σ)
    eventRank (fun _ _ h => finSumFinEquiv.injective (Fin.ext h))
    (stableEventOrder time σ) (stableEventOrder_nodup time σ)
    (stableEventOrder_all_mem time σ)
    ((stableEventOrder_pairwise time σ).imp fun {a b} h => (eventPrecedes_iff time σ a b).1 h)
    (Sum.map owner (id : Fin n → Fin n))
  · rintro (a | a) (x | x) <;> simp [sourceEventBlock, eq_comm]
  · rintro (x | x) <;> rfl
  · rintro (x | x) (y | y) h
    · exact hmono h
    · exact (owner x).isLt.le.trans (Nat.le_add_right _ y.val)
    · exact False.elim (not_le_of_gt y.isLt (Nat.le_trans (Nat.le_add_right _ x.val) h))
    · simpa [eventRank] using Nat.add_le_add_left (Nat.le_of_add_le_add_left h) k
  · rintro (a | v)
    · apply List.pairwise_map.mpr
      exact (List.pairwise_lt_finRange m).filter _
    · simp [sourceEventBlock]

end Combinatorics
