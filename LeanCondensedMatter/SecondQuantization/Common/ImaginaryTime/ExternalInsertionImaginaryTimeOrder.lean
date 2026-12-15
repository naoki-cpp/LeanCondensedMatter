import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Cut
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.Order.ListFlatMap
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic

set_option linter.style.header false

/-!
# Imaginary-time event and atomic-leg order for external insertions

This module supplies statistics-independent imaginary-time ordering coordinates for
arbitrary external insertions. It does not assign fermionic exchange signs.

The data are:

* sort the `2 * E` external events together with `n` interaction events by imaginary time;
* expand that event order to the corresponding atomic legs;
* identify the time-ordered atomic positions with the fixed flattened
  `ExternalInsertionDiagram` positions.

Further transport and locality lemmas are intentionally deferred until a concrete amplitude
factorization proof needs them.
-/

namespace SecondQuantization
namespace Common

/-- External and interaction events in the arbitrary-external time-ordered family. -/
abbrev ExternalInsertionTimedEvent (E n : ℕ) : Type :=
  Fin (2 * E) ⊕ Fin n

/-- Imaginary time of an external or interaction event. -/
def externalInsertionTimedEventTime {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ExternalInsertionTimedEvent E n → ℝ
  | .inl e => externalTime e
  | .inr v => σ v

/-- Canonical external-first rank used to resolve equal-time ties. -/
def externalInsertionTimedEventRank {E n : ℕ}
    (event : ExternalInsertionTimedEvent E n) : ℕ :=
  ((finSumFinEquiv : ExternalInsertionTimedEvent E n ≃ Fin (2 * E + n)) event).val

private def externalInsertionTimedEventKey {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a : ExternalInsertionTimedEvent E n) : OrderDual ℝ ×ₗ ℕ :=
  toLex (OrderDual.toDual (externalInsertionTimedEventTime externalTime σ a),
    externalInsertionTimedEventRank a)

/-- Imaginary-time precedence is the pullback of Mathlib's lexicographic order,
with descending time and ascending canonical rank. -/
def externalInsertionTimedEventBeforeOrEqual {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a b : ExternalInsertionTimedEvent E n) : Prop :=
  externalInsertionTimedEventKey externalTime σ a ≤ externalInsertionTimedEventKey externalTime σ b

private theorem externalInsertionTimedEventBeforeOrEqual_iff {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a b : ExternalInsertionTimedEvent E n) :
    externalInsertionTimedEventBeforeOrEqual externalTime σ a b ↔
      externalInsertionTimedEventTime externalTime σ b <
        externalInsertionTimedEventTime externalTime σ a ∨
      (externalInsertionTimedEventTime externalTime σ a =
        externalInsertionTimedEventTime externalTime σ b ∧
        externalInsertionTimedEventRank a ≤ externalInsertionTimedEventRank b) := by
  simp [externalInsertionTimedEventBeforeOrEqual, externalInsertionTimedEventKey,
    Prod.Lex.toLex_le_toLex]

instance {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Std.Total (externalInsertionTimedEventBeforeOrEqual externalTime σ) :=
  ⟨fun a b => le_total (externalInsertionTimedEventKey externalTime σ a)
    (externalInsertionTimedEventKey externalTime σ b)⟩

instance {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    IsTrans (ExternalInsertionTimedEvent E n) (externalInsertionTimedEventBeforeOrEqual externalTime σ) :=
  ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩

instance {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Std.Antisymm (externalInsertionTimedEventBeforeOrEqual externalTime σ) :=
  ⟨fun a b hab hba => by
    have hkey : externalInsertionTimedEventKey externalTime σ a =
        externalInsertionTimedEventKey externalTime σ b := le_antisymm hab hba
    apply finSumFinEquiv.injective
    apply Fin.ext
    exact congrArg (fun x : OrderDual ℝ ×ₗ ℕ => (ofLex x).2) hkey⟩

private def canonicalExternalInsertionTimedEvents (E n : ℕ) :
    List (ExternalInsertionTimedEvent E n) :=
  List.ofFn fun p : Fin (2 * E + n) =>
    (finSumFinEquiv :
      ExternalInsertionTimedEvent E n ≃ Fin (2 * E + n)).symm p

/-- All external and interaction events sorted by decreasing imaginary time.
Equal-time events use the fixed flattened external-first rank. -/
noncomputable def orderedExternalInsertionTimedEvents {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    List (ExternalInsertionTimedEvent E n) := by
  classical
  exact List.insertionSort
    (externalInsertionTimedEventBeforeOrEqual externalTime σ)
    (canonicalExternalInsertionTimedEvents E n)

/-- The two fixed external times in their canonical external-event order. -/
def twoPointExternalTimes (τ τ' : ℝ) : Fin 2 → ℝ :=
  fun e => if e = 0 then τ else τ'

@[simp]
theorem twoPointExternalTimes_zero (τ τ' : ℝ) : twoPointExternalTimes τ τ' 0 = τ := by
  simp [twoPointExternalTimes]

@[simp]
theorem twoPointExternalTimes_one (τ τ' : ℝ) : twoPointExternalTimes τ τ' 1 = τ' := by
  simp [twoPointExternalTimes]

/-- At order zero, two external events are sorted by time, with the first event
retaining priority at equal times. -/
theorem orderedExternalInsertionTimedEvents_two_zero (τ τ' : ℝ) (σ : Fin 0 → ℝ) :
    orderedExternalInsertionTimedEvents (E := 1) (twoPointExternalTimes τ τ') σ =
      if τ < τ' then [Sum.inl 1, Sum.inl 0] else [Sum.inl 0, Sum.inl 1] := by
  classical
  have hrank : externalInsertionTimedEventRank (E := 1) (n := 0) (Sum.inl 0) ≤
      externalInsertionTimedEventRank (E := 1) (n := 0) (Sum.inl 1) := by decide
  have hrel : externalInsertionTimedEventBeforeOrEqual (E := 1) (twoPointExternalTimes τ τ')
      σ (Sum.inl 0) (Sum.inl 1) ↔ ¬ τ < τ' := by
    rw [externalInsertionTimedEventBeforeOrEqual_iff]
    change τ' < τ ∨ (τ = τ' ∧ _) ↔ ¬ τ < τ'
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact not_lt_of_gt h
      · exact not_lt_of_ge h.ge
    · intro h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq.symm, hrank⟩
  have hcanonical : canonicalExternalInsertionTimedEvents 1 0 = [Sum.inl 0, Sum.inl 1] := by
    decide
  by_cases h : τ < τ' <;>
    simp [orderedExternalInsertionTimedEvents, hcanonical, List.insertionSort_nil, hrel, h]

private theorem orderedExternalInsertionTimedEvents_perm {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    List.Perm (orderedExternalInsertionTimedEvents externalTime σ)
      (canonicalExternalInsertionTimedEvents E n) := by
  classical
  exact List.perm_insertionSort _ _

/-- Scalar products over the sorted mixed events are independent of their order. -/
theorem prod_orderedExternalInsertionTimedEvents {R : Type*} [CommMonoid R]
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a : ExternalInsertionTimedEvent E n → R) :
    ((orderedExternalInsertionTimedEvents externalTime σ).map a).prod =
      ∏ e : ExternalInsertionTimedEvent E n, a e := by
  classical
  have hprod : ∀ (k : ℕ) (f : Fin k → R),
      (List.ofFn f).prod = ∏ i, f i := by
    intro k
    induction k with
    | zero =>
        intro f
        simp
    | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
  rw [((orderedExternalInsertionTimedEvents_perm externalTime σ).map a).prod_eq,
    canonicalExternalInsertionTimedEvents, List.map_ofFn, hprod]
  exact Equiv.prod_comp
    (finSumFinEquiv : ExternalInsertionTimedEvent E n ≃ Fin (2 * E + n)).symm a

/-- Stable mixed ordering contains no duplicate events. -/
theorem orderedExternalInsertionTimedEvents_nodup {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (orderedExternalInsertionTimedEvents externalTime σ).Nodup :=
  (orderedExternalInsertionTimedEvents_perm externalTime σ).nodup_iff.mpr (by
    unfold canonicalExternalInsertionTimedEvents
    exact List.nodup_ofFn_ofInjective
      ((finSumFinEquiv :
        ExternalInsertionTimedEvent E n ≃ Fin (2 * E + n)).symm.injective))

/-- Stable mixed ordering contains every event. -/
theorem orderedExternalInsertionTimedEvents_all_mem {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ∀ event : ExternalInsertionTimedEvent E n,
      event ∈ orderedExternalInsertionTimedEvents externalTime σ := by
  intro event
  apply (orderedExternalInsertionTimedEvents_perm externalTime σ).symm.subset
  rw [canonicalExternalInsertionTimedEvents, List.mem_ofFn]
  exact ⟨
    (finSumFinEquiv :
      ExternalInsertionTimedEvent E n ≃ Fin (2 * E + n)) event,
    by simp⟩

/-- Stable mixed ordering is pairwise sorted. -/
theorem orderedExternalInsertionTimedEvents_pairwise {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (orderedExternalInsertionTimedEvents externalTime σ).Pairwise
      (externalInsertionTimedEventBeforeOrEqual externalTime σ) := by
  classical
  exact List.pairwise_insertionSort _ _

/-- With no external events and strictly decreasing interaction times, the stable
mixed-event sort leaves the canonical interaction-slot order unchanged. -/
private theorem orderedExternalInsertionTimedEvents_zero_eq_canonical_of_strictAnti
    {n : ℕ} (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    orderedExternalInsertionTimedEvents (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ =
      canonicalExternalInsertionTimedEvents 0 n := by
  classical
  unfold orderedExternalInsertionTimedEvents
  apply List.Pairwise.insertionSort_eq
  rw [canonicalExternalInsertionTimedEvents, List.pairwise_ofFn]
  intro a b hab
  cases ha :
      (finSumFinEquiv : ExternalInsertionTimedEvent 0 n ≃ Fin (0 + n)).symm a with
  | inl i => exact i.elim0
  | inr i =>
    cases hb :
        (finSumFinEquiv : ExternalInsertionTimedEvent 0 n ≃ Fin (0 + n)).symm b with
    | inl j => exact j.elim0
    | inr j =>
      have hai : (i : ℕ) = (a : ℕ) := by
        have h := congrArg Fin.val
          ((finSumFinEquiv : ExternalInsertionTimedEvent 0 n ≃ Fin (0 + n)).apply_symm_apply a)
        rw [ha, finSumFinEquiv_apply_right] at h
        simpa using h
      have hbj : (j : ℕ) = (b : ℕ) := by
        have h := congrArg Fin.val
          ((finSumFinEquiv : ExternalInsertionTimedEvent 0 n ≃ Fin (0 + n)).apply_symm_apply b)
        rw [hb, finSumFinEquiv_apply_right] at h
        simpa using h
      have hij : i < j := Fin.lt_def.mpr (by omega)
      simp only [externalInsertionTimedEventBeforeOrEqual_iff]
      left
      simpa only [ha, hb, externalInsertionTimedEventTime] using hσ hij

/-- On the strictly decreasing interaction-time chamber, the stable
two-insertion order consists of the three successive interaction segments
separated by the two external events. Equal-time interactions are placed
after the corresponding external event, and the first external event
precedes the second when their times coincide. -/
theorem orderedExternalInsertionTimedEvents_two_eq_cut {n : ℕ}
    (c d : ℝ) (hcd : c ≤ d) (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    orderedExternalInsertionTimedEvents (E := 1) (twoPointExternalTimes d c) σ =
      let l := List.ofFn (fun i : Fin n => (Sum.inr i : ExternalInsertionTimedEvent 1 n))
      let k := intervalIntegral.orderedSimplexAboveCutCount d σ
      let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
      l.take k ++ Sum.inl 0 ::
        ((l.drop k).take m ++ Sum.inl 1 :: l.drop (k + m)) := by
  classical
  let l := List.ofFn (fun i : Fin n => (Sum.inr i : ExternalInsertionTimedEvent 1 n))
  let k := intervalIntegral.orderedSimplexAboveCutCount d σ
  let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
  let a : ExternalInsertionTimedEvent 1 n := Sum.inl 0
  let b : ExternalInsertionTimedEvent 1 n := Sum.inl 1
  let mid := (l.drop k).take m
  let rest := (l.drop k).drop m
  let R := externalInsertionTimedEventBeforeOrEqual (E := 1) (twoPointExternalTimes d c) σ
  let target := l.take k ++ a :: (mid ++ b :: rest)
  have hsum : k + m = intervalIntegral.orderedSimplexAboveCutCount c σ := by
    dsimp [k, m]
    have h := intervalIntegral.orderedSimplexAboveCutCount_antitone hcd σ
    omega
  have htake (x : ExternalInsertionTimedEvent 1 n) (hx : x ∈ l.take k) :
      ∃ i : Fin n, x = Sum.inr i ∧ i.val < k := by
    obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.mp hx
    have hp' : p < k ∧ p < n := by simpa [l, Nat.lt_min] using hp
    refine ⟨⟨p, hp'.2⟩, ?_, hp'.1⟩
    simpa only [l, List.getElem_take, List.getElem_ofFn] using he.symm
  have hmid (x : ExternalInsertionTimedEvent 1 n) (hx : x ∈ mid) :
      ∃ i : Fin n, x = Sum.inr i ∧ k ≤ i.val ∧ i.val < k + m := by
    obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.mp hx
    have hp' : p < m ∧ p < n - k := by simpa [mid, l, Nat.lt_min] using hp
    refine ⟨⟨k + p, by omega⟩, ?_, ?_, ?_⟩
    · simpa only [mid, l, List.getElem_take, List.getElem_drop, List.getElem_ofFn] using he.symm
    · change k ≤ k + p
      omega
    · change k + p < k + m
      exact Nat.add_lt_add_left hp'.1 k
  have hrest (x : ExternalInsertionTimedEvent 1 n) (hx : x ∈ rest) :
      ∃ i : Fin n, x = Sum.inr i ∧ k + m ≤ i.val := by
    have hx' : x ∈ l.drop (k + m) := by simpa [rest] using hx
    obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.mp hx'
    have hp' : p < n - (k + m) := by simpa [l] using hp
    refine ⟨⟨k + m + p, by omega⟩, ?_, ?_⟩
    · simpa only [l, List.getElem_drop, List.getElem_ofFn] using he.symm
    · change k + m ≤ k + m + p
      omega
  have hrel (i j : Fin n) (hij : i.val < j.val) : R (Sum.inr i) (Sum.inr j) := by
    apply (externalInsertionTimedEventBeforeOrEqual_iff _ σ _ _).2
    exact Or.inl (hσ (Fin.lt_def.mpr hij))
  have hbefore (i : Fin n) (e : Fin 2) (hi : twoPointExternalTimes d c e < σ i) :
      R (Sum.inr i) (Sum.inl e) :=
    (externalInsertionTimedEventBeforeOrEqual_iff _ σ _ _).2 (Or.inl hi)
  have hafter (i : Fin n) (e : Fin 2) (hi : σ i ≤ twoPointExternalTimes d c e) :
      R (Sum.inl e) (Sum.inr i) := by
    apply (externalInsertionTimedEventBeforeOrEqual_iff _ σ _ _).2
    rcases lt_or_eq_of_le hi with ht | ht
    · exact Or.inl ht
    · refine Or.inr ⟨ht.symm, ?_⟩
      simp [externalInsertionTimedEventRank]
      omega
  have hab : R a b := by
    apply (externalInsertionTimedEventBeforeOrEqual_iff _ σ _ _).2
    rcases lt_or_eq_of_le hcd with ht | ht
    · exact Or.inl (by simpa [a, b, externalInsertionTimedEventTime] using ht)
    · refine Or.inr ⟨?_, ?_⟩
      · simpa [a, b, externalInsertionTimedEventTime] using ht.symm
      · simp [a, b, externalInsertionTimedEventRank]
  have hupper (i : Fin n) : i.val < k ↔ d < σ i :=
    intervalIntegral.lt_orderedSimplexAboveCutCount_iff d σ hσ i
  have hlower (i : Fin n) : i.val < k + m ↔ c < σ i := by
    rw [hsum]
    exact intervalIntegral.lt_orderedSimplexAboveCutCount_iff c σ hσ i
  have hl : l.Pairwise R := by
    change (List.ofFn (fun i : Fin n => (Sum.inr i : ExternalInsertionTimedEvent 1 n))).Pairwise R
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hrel i j hij
  have htail : (mid ++ b :: rest).Pairwise R := by
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hl.drop.take, ⟨?_, hl.drop.drop⟩, ?_⟩
    · intro x hx
      obtain ⟨i, rfl, hi⟩ := hrest x hx
      have ht : σ i ≤ c := le_of_not_gt (fun ht => (not_lt_of_ge hi) ((hlower i).2 ht))
      exact hafter i 1 (by simpa using ht)
    · intro x hx y hy
      obtain ⟨i, rfl, _, hi⟩ := hmid x hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hbefore i 1 (by simpa using (hlower i).1 hi)
      · obtain ⟨j, rfl, hj⟩ := hrest y hy
        exact hrel i j (hi.trans_le hj)
  have hsorted : target.Pairwise R := by
    dsimp [target]
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hl.take, ⟨?_, htail⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, rfl, hi, _⟩ := hmid x hx
        have ht : σ i ≤ d := le_of_not_gt (fun ht => (not_lt_of_ge hi) ((hupper i).2 ht))
        exact hafter i 0 (by simpa using ht)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · obtain ⟨i, rfl, hi⟩ := hrest x hx
          have hik : k ≤ i.val := by omega
          have ht : σ i ≤ d := le_of_not_gt (fun ht => (not_lt_of_ge hik) ((hupper i).2 ht))
          exact hafter i 0 (by simpa using ht)
    · intro x hx y hy
      obtain ⟨i, rfl, hi⟩ := htake x hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hbefore i 0 (by simpa using (hupper i).1 hi)
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨j, rfl, hj, _⟩ := hmid y hy
          exact hrel i j (hi.trans_le hj)
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hbefore i 1 (by simpa using hcd.trans_lt ((hupper i).1 hi))
          · obtain ⟨j, rfl, hj⟩ := hrest y hy
            exact hrel i j (by omega)
  have htailperm : List.Perm (mid ++ b :: rest) (b :: l.drop k) := by
    simpa [mid, rest] using
      (List.perm_middle (a := b) (l₁ := mid) (l₂ := rest))
  have hperm : List.Perm target (a :: b :: l) := by
    have h₁ := (htailperm.cons a).append_left (l.take k)
    have h₂ := List.perm_middle (a := a) (l₁ := l.take k) (l₂ := b :: l.drop k)
    have h₃ : List.Perm (l.take k ++ b :: l.drop k) (b :: l) := by
      simpa using (List.perm_middle (a := b) (l₁ := l.take k) (l₂ := l.drop k))
    exact h₁.trans (h₂.trans (h₃.cons a))
  have hln : l.Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ h => Sum.inr.inj h)
  have ha : a ∉ l := by simp [a, l, List.mem_ofFn]
  have hb : b ∉ l := by simp [b, l, List.mem_ofFn]
  have hab' : a ≠ b := by
    intro h
    have h' : (0 : Fin 2) = 1 := Sum.inl.inj h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  have hbaseN : (a :: b :: l).Nodup := by simp [hab', ha, hb, hln]
  have htargetN := hperm.nodup_iff.mpr hbaseN
  have hall (x : ExternalInsertionTimedEvent 1 n) : x ∈ target := by
    apply hperm.mem_iff.mpr
    cases x with
    | inl e => fin_cases e <;> simp [a, b]
    | inr i => simp [l, List.mem_ofFn]
  have hsub := (orderedExternalInsertionTimedEvents_nodup (E := 1)
    (twoPointExternalTimes d c) σ).subperm (fun x _ => hall x)
  have hrev := htargetN.subperm (fun x _ =>
    orderedExternalInsertionTimedEvents_all_mem (E := 1) (twoPointExternalTimes d c) σ x)
  have heq := List.Perm.eq_of_pairwise'
    (orderedExternalInsertionTimedEvents_pairwise (E := 1) (twoPointExternalTimes d c) σ)
    hsorted (hsub.antisymm hrev)
  simpa [target, mid, rest, a, b, l, k, m] using heq

/-- Expanding a finite weighted interaction at every vertex of a stable
mixed-event product gives a sum over independent vertex labels. The
external factors remain fixed; no commutation of the algebra elements
is required. -/
theorem orderedExternalInsertionTimedEvents_prod_sum
    {R A Label : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype Label]
    {E n : ℕ} (times : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (ext : Fin (2 * E) → A) (vertex : Fin n → Label → A) (g : Label → R) :
    ((orderedExternalInsertionTimedEvents times σ).map
      (Sum.elim ext (fun i => ∑ q : Label, g q • vertex i q))).prod =
      ∑ q : Fin n → Label, (∏ i, g (q i)) •
        ((orderedExternalInsertionTimedEvents times σ).map
          (Sum.elim ext (fun i => vertex i (q i)))).prod := by
  classical
  let L := orderedExternalInsertionTimedEvents times σ
  let e : Fin L.length ≃ ExternalInsertionTimedEvent E n :=
    Equiv.ofBijective L.get
      ⟨(orderedExternalInsertionTimedEvents_nodup times σ).injective_get,
        fun a => List.mem_iff_get.mp (orderedExternalInsertionTimedEvents_all_mem times σ a)⟩
  let P := MultilinearMap.domDomCongr e
    (MultilinearMap.mkPiAlgebraFin R L.length A)
  let Q := P.currySum ext
  have hprod (F : ExternalInsertionTimedEvent E n → A) :
      P F = (L.map F).prod := by
    change (List.ofFn (fun i : Fin L.length => F L[(i : ℕ)])).prod = _
    rw [List.ofFn_getElem_eq_map]
  have hQ (F : Fin n → A) :
      Q F = (L.map (Sum.elim ext F)).prod := by
    change P (Sum.elim ext F) = _
    exact hprod _
  change (L.map (Sum.elim ext (fun i => ∑ q : Label, g q • vertex i q))).prod = _
  rw [← hQ, Q.map_sum (fun i q => g q • vertex i q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [Q.map_smul_univ (fun i => g (q i)) (fun i => vertex i (q i))]
  simp only [RingHom.id_apply, hQ, L]

/-- The ordered product with two fixed insertions is the product of the
three consecutive interaction blocks and the two external operators. -/
theorem orderedExternalInsertionTimedEvents_prod_two_eq_cut
    {A : Type*} [Monoid A] {n : ℕ}
    (c d : ℝ) (hcd : c ≤ d) (σ : Fin n → ℝ) (hσ : StrictAnti σ)
    (ext : Fin 2 → A) (vertex : Fin n → A) :
    ((orderedExternalInsertionTimedEvents (E := 1) (twoPointExternalTimes d c) σ).map
      (Sum.elim ext vertex)).prod =
      let xs := List.ofFn vertex
      let k := intervalIntegral.orderedSimplexAboveCutCount d σ
      let m := intervalIntegral.orderedSimplexAboveCutCount c σ - k
      (xs.take k).prod * ext 0 *
        (((xs.drop k).take m).prod * ext 1 * (xs.drop (k + m)).prod) := by
  rw [orderedExternalInsertionTimedEvents_two_eq_cut c d hcd σ hσ]
  simp only [List.map_append, List.map_cons, List.map_take, List.map_drop,
    List.map_ofFn, Function.comp_def, Sum.elim_inr, Sum.elim_inl,
    List.prod_append, List.prod_cons, mul_assoc]

variable {E₁ E₂ m n : ℕ}

private theorem externalInsertionTimedEventBeforeOrEqual_map_iff
    {fExternal : Fin (2 * E₁) → Fin (2 * E₂)}
    {fInteraction : Fin m → Fin n}
    (hExternal : StrictMono fExternal) (hInteraction : StrictMono fInteraction)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ)
    (a b : ExternalInsertionTimedEvent E₁ m) :
    externalInsertionTimedEventBeforeOrEqual externalTime σ
        (Sum.map fExternal fInteraction a)
        (Sum.map fExternal fInteraction b) ↔
      externalInsertionTimedEventBeforeOrEqual
        (externalTime ∘ fExternal) (σ ∘ fInteraction) a b := by
  simp only [externalInsertionTimedEventBeforeOrEqual_iff, externalInsertionTimedEventRank]
  rw [Combinatorics.finSumFinEquiv_map_val_le_iff hExternal hInteraction a b]
  cases a <;> cases b <;> rfl

/-- Increasing external/interaction slot reindexings embed the locally ordered mixed events as a
sublist of the ambient mixed-event order. -/
private theorem orderedExternalInsertionTimedEvents_map_sublist
    {fExternal : Fin (2 * E₁) → Fin (2 * E₂)}
    {fInteraction : Fin m → Fin n}
    (hExternal : StrictMono fExternal) (hInteraction : StrictMono fInteraction)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ) :
    List.Sublist
      ((orderedExternalInsertionTimedEvents
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).map
          (Sum.map fExternal fInteraction))
      (orderedExternalInsertionTimedEvents externalTime σ) := by
  classical
  let localRel :=
    externalInsertionTimedEventBeforeOrEqual
      (externalTime ∘ fExternal) (σ ∘ fInteraction)
  let ambientRel := externalInsertionTimedEventBeforeOrEqual externalTime σ
  have hLocalPairwise :
      (orderedExternalInsertionTimedEvents
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).Pairwise localRel :=
    orderedExternalInsertionTimedEvents_pairwise
      (externalTime ∘ fExternal) (σ ∘ fInteraction)
  have hMappedPairwise :
      ((orderedExternalInsertionTimedEvents
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).map
          (Sum.map fExternal fInteraction)).Pairwise ambientRel := by
    rw [List.pairwise_map]
    exact hLocalPairwise.imp fun {a b} hab =>
      (externalInsertionTimedEventBeforeOrEqual_map_iff
        hExternal hInteraction externalTime σ a b).2 hab
  have hMapInjective :
      Function.Injective (Sum.map fExternal fInteraction) := by
    simpa using
      (Sum.map_injective.mpr ⟨hExternal.injective, hInteraction.injective⟩)
  have hMappedNodup :
      ((orderedExternalInsertionTimedEvents
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).map
          (Sum.map fExternal fInteraction)).Nodup :=
    List.Nodup.map hMapInjective
      (orderedExternalInsertionTimedEvents_nodup
        (externalTime ∘ fExternal) (σ ∘ fInteraction))
  have hSubperm : List.Subperm
      ((orderedExternalInsertionTimedEvents
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).map
          (Sum.map fExternal fInteraction))
      (orderedExternalInsertionTimedEvents externalTime σ) :=
    hMappedNodup.subperm fun event _ =>
      orderedExternalInsertionTimedEvents_all_mem externalTime σ event
  have hAmbientPairwise :
      (orderedExternalInsertionTimedEvents externalTime σ).Pairwise ambientRel :=
    orderedExternalInsertionTimedEvents_pairwise externalTime σ
  exact List.sublist_of_subperm_of_pairwise
    (r := ambientRel) hSubperm hMappedPairwise hAmbientPairwise

/-- The standard external-insertion leg type with `n` ordered interaction slots. -/
abbrev OrderedExternalInsertionLeg (E n : ℕ) : Type :=
  ExternalInsertionLeg E (Finset.univ : Finset (Fin n))

/-- Transport a canonical external-insertion leg along reindexings of the external and interaction slots. -/
def orderedExternalInsertionLegMap {E₁ E₂ m n : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n) :
    OrderedExternalInsertionLeg E₁ m → OrderedExternalInsertionLeg E₂ n :=
  Sum.map fExternal <|
    Prod.map (fun v => ⟨fInteraction v.1, Finset.mem_univ _⟩) id

/-- Atomic legs contributed by one mixed event. -/
def externalInsertionTimedEventAtomicLegs {E n : ℕ} :
    ExternalInsertionTimedEvent E n → List (OrderedExternalInsertionLeg E n)
  | .inl e => [Sum.inl e]
  | .inr v => List.ofFn fun l : Fin 4 =>
      Sum.inr (⟨v, Finset.mem_univ v⟩, l)

private theorem externalInsertionTimedEventAtomicLegs_map
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (event : ExternalInsertionTimedEvent E₁ m) :
    externalInsertionTimedEventAtomicLegs (Sum.map fExternal fInteraction event) =
      (externalInsertionTimedEventAtomicLegs event).map
        (orderedExternalInsertionLegMap fExternal fInteraction) := by
  cases event <;> simp [externalInsertionTimedEventAtomicLegs, orderedExternalInsertionLegMap]

/-- Atomic leg identities in mixed-time event order. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicLegs {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    List (OrderedExternalInsertionLeg E n) :=
  (orderedExternalInsertionTimedEvents externalTime σ).flatMap
    externalInsertionTimedEventAtomicLegs

/-- Increasing external/interaction slot reindexings embed the local mixed atomic-leg
order as a sublist of the ambient mixed atomic-leg order. -/
private theorem externalInsertionMixedTimeOrderedAtomicLegs_map_sublist
    {fExternal : Fin (2 * E₁) → Fin (2 * E₂)}
    {fInteraction : Fin m → Fin n}
    (hExternal : StrictMono fExternal) (hInteraction : StrictMono fInteraction)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ) :
    List.Sublist
      ((externalInsertionMixedTimeOrderedAtomicLegs
        (externalTime ∘ fExternal) (σ ∘ fInteraction)).map
          (orderedExternalInsertionLegMap fExternal fInteraction))
      (externalInsertionMixedTimeOrderedAtomicLegs externalTime σ) := by
  have h := (orderedExternalInsertionTimedEvents_map_sublist
    hExternal hInteraction externalTime σ).flatMap externalInsertionTimedEventAtomicLegs
  simpa [externalInsertionMixedTimeOrderedAtomicLegs, List.flatMap_map, List.map_flatMap,
    externalInsertionTimedEventAtomicLegs_map] using h

private theorem externalInsertionTimedEventAtomicLegs_nodup {E n : ℕ}
    (event : ExternalInsertionTimedEvent E n) :
    (externalInsertionTimedEventAtomicLegs event).Nodup := by
  cases event with
  | inl e => simp [externalInsertionTimedEventAtomicLegs]
  | inr v =>
      rw [externalInsertionTimedEventAtomicLegs]
      apply List.nodup_ofFn_ofInjective
      intro a b h
      exact congrArg Prod.snd (Sum.inr.inj h)

private theorem externalInsertionTimedEventAtomicLegs_disjoint {E n : ℕ}
    {a b : ExternalInsertionTimedEvent E n} (h : a ≠ b) :
    List.Disjoint (externalInsertionTimedEventAtomicLegs a)
      (externalInsertionTimedEventAtomicLegs b) := by
  cases a <;> cases b <;>
    simp_all [externalInsertionTimedEventAtomicLegs, ne_comm]

/-- On the strictly ordered vacuum-only time chamber, mixed atomic legs are
listed in the canonical flattened quartic-leg order. -/
private theorem externalInsertionMixedTimeOrderedAtomicLegs_zero_eq_flattened_of_strictAnti
    {n : ℕ} (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    externalInsertionMixedTimeOrderedAtomicLegs (E := 0)
        (Fin.elim0 : Fin 0 → ℝ) σ =
      List.ofFn (fun q : Fin (2 * (2 * n)) =>
        (Sum.inr
          (⟨(Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).1, Finset.mem_univ _⟩,
            (Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).2) : OrderedExternalInsertionLeg 0 n)) := by
  classical
  have hcanonical :
      canonicalExternalInsertionTimedEvents 0 n =
        List.ofFn (fun i : Fin n => (Sum.inr i : ExternalInsertionTimedEvent 0 n)) := by
    unfold canonicalExternalInsertionTimedEvents
    rw [List.ofFn_congr (Nat.zero_add n)]
    apply congrArg List.ofFn
    funext i
    have hcast :
        Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [hcast]
    exact finSumFinEquiv_symm_apply_natAdd i
  unfold externalInsertionMixedTimeOrderedAtomicLegs
  rw [orderedExternalInsertionTimedEvents_zero_eq_canonical_of_strictAnti σ hσ,
    hcanonical]
  have hflat :
      (List.ofFn (fun i : Fin n => (Sum.inr i : ExternalInsertionTimedEvent 0 n))).flatMap
          externalInsertionTimedEventAtomicLegs =
        (List.ofFn (fun i : Fin n =>
          List.ofFn (fun j : Fin 4 =>
            (Sum.inr (⟨i, Finset.mem_univ _⟩, j) :
              OrderedExternalInsertionLeg 0 n)))).flatten := by
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  rw [hflat]
  let g : Fin n → Fin 4 → OrderedExternalInsertionLeg 0 n :=
    fun i j => Sum.inr (⟨i, Finset.mem_univ _⟩, j)
  change (List.ofFn (fun i : Fin n => List.ofFn (g i))).flatten =
    List.ofFn (Combinatorics.FiniteIndex.evenBlockFamily 2 g)
  exact (Combinatorics.FiniteIndex.ofFn_blockEquiv
    (show 2 * (2 * n) = n * 4 by omega) g).symm

/-- The general mixed atomic-leg order has no duplicate identities. -/
theorem externalInsertionMixedTimeOrderedAtomicLegs_nodup {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (externalInsertionMixedTimeOrderedAtomicLegs externalTime σ).Nodup := by
  rw [externalInsertionMixedTimeOrderedAtomicLegs, List.nodup_flatMap]
  refine ⟨
    fun event _ => externalInsertionTimedEventAtomicLegs_nodup event,
    ?_⟩
  exact
    (orderedExternalInsertionTimedEvents_nodup externalTime σ).pairwise_of_forall_ne
      (fun _ _ _ _ h => externalInsertionTimedEventAtomicLegs_disjoint h)

/-- The general mixed atomic-leg order contains every canonical leg. -/
theorem externalInsertionMixedTimeOrderedAtomicLegs_all_mem {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ∀ leg : OrderedExternalInsertionLeg E n,
      leg ∈ externalInsertionMixedTimeOrderedAtomicLegs externalTime σ := by
  intro leg
  rw [externalInsertionMixedTimeOrderedAtomicLegs, List.mem_flatMap]
  cases leg with
  | inl e =>
      exact ⟨
        Sum.inl e,
        orderedExternalInsertionTimedEvents_all_mem externalTime σ (Sum.inl e),
        by simp [externalInsertionTimedEventAtomicLegs]⟩
  | inr p =>
      rcases p with ⟨⟨v, hv⟩, l⟩
      refine ⟨
        Sum.inr v,
        orderedExternalInsertionTimedEvents_all_mem externalTime σ (Sum.inr v),
        ?_⟩
      rw [externalInsertionTimedEventAtomicLegs, List.mem_ofFn]
      exact ⟨l, rfl⟩

/-- The general mixed atomic-leg order has one position per canonical leg. -/
theorem externalInsertionMixedTimeOrderedAtomicLegs_length {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (externalInsertionMixedTimeOrderedAtomicLegs externalTime σ).length =
      2 * (2 * n + E) := by
  let l := externalInsertionMixedTimeOrderedAtomicLegs externalTime σ
  have hcard :
      l.length = Fintype.card (OrderedExternalInsertionLeg E n) := by
    simpa using
      Fintype.card_congr
        (List.Nodup.getEquivOfForallMemList l
          (externalInsertionMixedTimeOrderedAtomicLegs_nodup externalTime σ)
          (externalInsertionMixedTimeOrderedAtomicLegs_all_mem externalTime σ))
  rw [hcard]
  simp [OrderedExternalInsertionLeg]
  omega

/-- Exact bijection from mixed-time atomic positions to canonical external-insertion legs. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (2 * n + E)) ≃ OrderedExternalInsertionLeg E n :=
  (finCongr
    (externalInsertionMixedTimeOrderedAtomicLegs_length externalTime σ).symm).trans
    (List.Nodup.getEquivOfForallMemList
      (externalInsertionMixedTimeOrderedAtomicLegs externalTime σ)
      (externalInsertionMixedTimeOrderedAtomicLegs_nodup externalTime σ)
      (externalInsertionMixedTimeOrderedAtomicLegs_all_mem externalTime σ))

/-- The mixed-time atomic leg enumeration agrees with the event-level
flattened list. This is the interface needed to identify products of full
time-ordered vertices with products of their individual atomic fields. -/
theorem externalInsertionMixedTimeOrderedAtomicLegs_eq_ofFn {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    externalInsertionMixedTimeOrderedAtomicLegs externalTime σ =
      List.ofFn (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ) := by
  let legs := externalInsertionMixedTimeOrderedAtomicLegs externalTime σ
  have h : legs.length = 2 * (2 * n + E) :=
    externalInsertionMixedTimeOrderedAtomicLegs_length externalTime σ
  have hlist :
      List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
        legs.get (Fin.cast h.symm p)) = legs := by
    exact (List.ofFn_congr h legs.get).symm.trans (List.ofFn_get legs)
  change legs = List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
    legs.get (Fin.cast h.symm p))
  exact hlist.symm

/-- The mixed position occupied by a canonical external-insertion leg identity. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicLegPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E n) : Fin (2 * (2 * n + E)) :=
  (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ).symm leg

@[simp]
theorem externalInsertionMixedTimeOrderedAtomicLegEquiv_position {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E n) :
    externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ leg) = leg :=
  (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ).apply_symm_apply leg

/-- Increasing reindexings of the external and interaction slots embed the local mixed atomic
positions strictly monotonically into the ambient mixed atomic order. -/
theorem externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
    {fExternal : Fin (2 * E₁) → Fin (2 * E₂)}
    {fInteraction : Fin m → Fin n}
    (hExternal : StrictMono fExternal) (hInteraction : StrictMono fInteraction)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ) :
    StrictMono (fun p : Fin (2 * (2 * m + E₁)) =>
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap fExternal fInteraction
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (externalTime ∘ fExternal) (σ ∘ fInteraction) p))) := by
  let localLegs :=
    externalInsertionMixedTimeOrderedAtomicLegs
      (externalTime ∘ fExternal) (σ ∘ fInteraction)
  let ambientLegs := externalInsertionMixedTimeOrderedAtomicLegs externalTime σ
  let legMap := orderedExternalInsertionLegMap fExternal fInteraction
  have hSub : (localLegs.map legMap).Sublist ambientLegs := by
    simpa [localLegs, ambientLegs, legMap] using
      (externalInsertionMixedTimeOrderedAtomicLegs_map_sublist
        hExternal hInteraction externalTime σ)
  obtain ⟨positionEmbedding, hget⟩ :=
    List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hSub
  have hLocalLength :
      (localLegs.map legMap).length = 2 * (2 * m + E₁) := by
    simpa [localLegs] using
      (externalInsertionMixedTimeOrderedAtomicLegs_length
        (externalTime ∘ fExternal) (σ ∘ fInteraction))
  have hAmbientLength :
      ambientLegs.length = 2 * (2 * n + E₂) := by
    simpa [ambientLegs] using
      (externalInsertionMixedTimeOrderedAtomicLegs_length externalTime σ)
  have hLocalGet (p : Fin (2 * (2 * m + E₁))) :
      (localLegs.map legMap).get ((Fin.castOrderIso hLocalLength.symm) p) =
        legMap (externalInsertionMixedTimeOrderedAtomicLegEquiv
          (externalTime ∘ fExternal) (σ ∘ fInteraction) p) := by
    simp only [List.get_eq_getElem, List.getElem_map]
    apply congrArg legMap
    change localLegs.get _ = localLegs.get _
    apply congrArg localLegs.get
    apply Fin.ext
    rfl
  have hAmbientGet (p : Fin ambientLegs.length) :
      externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
          ((Fin.castOrderIso hAmbientLength) p) =
        ambientLegs.get p := by
    change ambientLegs.get _ = ambientLegs.get p
    congr
  have hPosition (p : Fin (2 * (2 * m + E₁))) :
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (legMap (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (externalTime ∘ fExternal) (σ ∘ fInteraction) p)) =
        (Fin.castOrderIso hAmbientLength)
          (positionEmbedding ((Fin.castOrderIso hLocalLength.symm) p)) := by
    apply (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ).injective
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position, hAmbientGet]
    rw [← hget]
    exact (hLocalGet p).symm
  intro p q hpq
  dsimp only [legMap] at hPosition ⊢
  rw [hPosition p, hPosition q]
  exact (Fin.castOrderIso hAmbientLength).strictMono
    (positionEmbedding.strictMono
      ((Fin.castOrderIso hLocalLength.symm).strictMono hpq))

/-- On an ordered vacuum-only time chamber, the canonical quartic leg order
agrees with mixed-time atomic positions. -/
theorem externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
    {n : ℕ} (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    StrictMono (fun q : Fin (2 * (2 * n)) =>
      externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0)
        (Fin.elim0 : Fin 0 → ℝ) σ
        (Sum.inr
          (⟨(Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).1, Finset.mem_univ _⟩,
            (Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).2))) := by
  let leg (q : Fin (2 * (2 * n))) : OrderedExternalInsertionLeg 0 n :=
    Sum.inr (⟨(Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).1, Finset.mem_univ _⟩,
      (Combinatorics.FiniteIndex.evenBlockEquiv 2 n q).2)
  let position (q : Fin (2 * (2 * n))) : Fin (2 * (2 * n + 0)) :=
    externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0)
      (Fin.elim0 : Fin 0 → ℝ) σ (leg q)
  have hlist :=
    externalInsertionMixedTimeOrderedAtomicLegs_zero_eq_flattened_of_strictAnti σ hσ
  have hcard : 2 * (2 * n) = 2 * (2 * n + 0) := by omega
  have hforward (q : Fin (2 * (2 * n))) :
      externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
          (Fin.elim0 : Fin 0 → ℝ) σ (Fin.cast hcard q) = leg q := by
    unfold externalInsertionMixedTimeOrderedAtomicLegEquiv
    simp only [Equiv.trans_apply, List.Nodup.getEquivOfForallMemList_apply,
      finCongr_apply]
    simp [hlist, leg]
  have hposition (q : Fin (2 * (2 * n))) :
      position q = Fin.cast hcard q := by
    apply (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
      (Fin.elim0 : Fin 0 → ℝ) σ).injective
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    exact (hforward q).symm
  intro p q hpq
  change position p < position q
  simpa only [hposition, Fin.lt_def, Fin.val_cast] using hpq

/-- Permutation from the fixed flattened diagram-leg order to mixed-time atomic positions. -/
noncomputable def externalInsertionStandardToMixedAtomicPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm (Fin (2 * (2 * n + E))) :=
  (finCongr (by simp)).trans
    ((externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).trans
      (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ).symm)

/-- The stable time ordering of the events, independent of their local leg counts. -/
noncomputable def externalInsertionMixedEventOrder {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * E + n) ≃ ExternalInsertionTimedEvent E n :=
  let events := orderedExternalInsertionTimedEvents externalTime σ
  let e := List.Nodup.getEquivOfForallMemList events
    (orderedExternalInsertionTimedEvents_nodup externalTime σ)
    (orderedExternalInsertionTimedEvents_all_mem externalTime σ)
  (finCongr (by
    have h := Fintype.card_congr e
    simpa using h.symm)).trans e

/-- Each event has its own local leg count. This construction uses the dependent
block enumeration, so no uniform arity or nonempty interaction block is required. -/
noncomputable def externalInsertionEventShuffleOfOrder {E n total : ℕ}
    (size : ExternalInsertionTimedEvent E n → ℕ)
    (order : Fin (2 * E + n) ≃ ExternalInsertionTimedEvent E n)
    (h : (∑ e, size e) = total) :
    Combinatorics.FamilySlotShuffleTo size total where
  slotEquiv :=
    ((Equiv.sigmaCongrLeft (β := fun e => Fin (size e)) order).symm.trans toLex).trans
      (Combinatorics.FiniteIndex.dependentBlockOrderIso (fun i => size (order i))
        ((Equiv.sum_comp order size).trans h)).toEquiv.symm
  strictMono := by
    intro e p q hpq
    apply (Combinatorics.FiniteIndex.dependentBlockOrderIso (fun i => size (order i))
      ((Equiv.sum_comp order size).trans h)).symm.strictMono
    obtain ⟨i, rfl⟩ := order.surjective e
    have hleft (l : Fin (size (order i))) :
        (Equiv.sigmaCongrLeft (β := fun e => Fin (size e)) order).symm ⟨order i, l⟩ =
          ⟨i, l⟩ := (Equiv.sigmaCongrLeft (β := fun e => Fin (size e)) order).symm_apply_apply ⟨i, l⟩
    change Sigma.Lex (· < ·) (fun _ => (· < ·))
      ((Equiv.sigmaCongrLeft (β := fun e => Fin (size e)) order).symm ⟨order i, p⟩)
      ((Equiv.sigmaCongrLeft (β := fun e => Fin (size e)) order).symm ⟨order i, q⟩)
    rw [hleft, hleft]
    exact Sigma.Lex.right _ _ hpq

/-- Legs from distinct events are ordered precisely by their event indices. -/
theorem externalInsertionEventShuffleOfOrder_lt_iff {E n total : ℕ}
    (size : ExternalInsertionTimedEvent E n → ℕ)
    (order : Fin (2 * E + n) ≃ ExternalInsertionTimedEvent E n)
    (h : (∑ e, size e) = total)
    (a b : ExternalInsertionTimedEvent E n) (hab : a ≠ b)
    (p : Fin (size a)) (q : Fin (size b)) :
    (externalInsertionEventShuffleOfOrder size order h).slotEquiv ⟨a, p⟩ <
      (externalInsertionEventShuffleOfOrder size order h).slotEquiv ⟨b, q⟩ ↔
      order.symm a < order.symm b := by
  obtain ⟨i, rfl⟩ := order.surjective a
  obtain ⟨j, rfl⟩ := order.surjective b
  have hij : i ≠ j := fun h => hab (congrArg order h)
  let e := Combinatorics.FiniteIndex.dependentBlockOrderIso (fun i => size (order i))
    ((Equiv.sum_comp order size).trans h)
  let f := Equiv.sigmaCongrLeft (β := fun a => Fin (size a)) order
  change e.symm (toLex (f.symm ⟨order i, p⟩)) <
    e.symm (toLex (f.symm ⟨order j, q⟩)) ↔
    order.symm (order i) < order.symm (order j)
  rw [e.symm.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hp : f.symm ⟨order i, p⟩ = ⟨i, p⟩ := f.symm_apply_apply ⟨i, p⟩
  have hq : f.symm ⟨order j, q⟩ = ⟨j, q⟩ := f.symm_apply_apply ⟨j, q⟩
  rw [hp, hq]
  change (toLex (⟨i, p⟩ : Σ k : Fin (2 * E + n), Fin (size (order k)))) <
    toLex ⟨j, q⟩ ↔ i < j
  rw [Sigma.Lex.lt_def]
  change (i < j ∨ ∃ h : i = j, _) ↔ i < j
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact (hij h).elim
  · exact Or.inl

/-- For singleton external events and even interaction events, the atomic sign
depends only on the relative order of external events. This applies to any
realization of the fixed and mixed ordered blocks. -/
theorem externalInsertionEventShuffle_sign {E n total : ℕ}
    {size : ExternalInsertionTimedEvent E n → ℕ}
    (fixed mixed : Combinatorics.FamilySlotShuffleTo size total)
    (r s : ExternalInsertionTimedEvent E n → ℕ)
    (hfixed : ∀ a b, a ≠ b → ∀ (p : Fin (size a)) (q : Fin (size b)),
      (fixed.slotEquiv ⟨a, p⟩ < fixed.slotEquiv ⟨b, q⟩) ↔ r a < r b)
    (hmixed : ∀ a b, a ≠ b → ∀ (p : Fin (size a)) (q : Fin (size b)),
      (mixed.slotEquiv ⟨a, p⟩ < mixed.slotEquiv ⟨b, q⟩) ↔ s a < s b)
    (hext : ∀ e : Fin (2 * E), size (.inl e) = 1)
    (heven : ∀ v : Fin n, 2 ∣ size (.inr v)) :
    Equiv.Perm.sign (fixed.ambientRelabel mixed) =
      (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
        if r (.inl a) < r (.inl b) ∧ s (.inl b) < s (.inl a) then 1 else 0) := by
  classical
  rw [Combinatorics.FamilySlotShuffleTo.ambientRelabel_sign_eq_oddBlockInversions
    fixed mixed r s hfixed hmixed]
  congr 1
  have hv (v : Fin n) : size (.inr v) % 2 = 0 := Nat.mod_eq_zero_of_dvd (heven v)
  simp_rw [Fintype.sum_sum_type]
  simp [hext, hv]

/-! The following fixed-width specialization is retained while the downstream
external-insertion amplitudes still use their original atomic coordinates. -/

/-! ## Event-block permutation parity -/

private abbrev externalInsertionEventBlockSize (E n : ℕ) :
    ExternalInsertionTimedEvent E n → ℕ
  | .inl _ => 1
  | .inr _ => 4

private def externalInsertionEventBlockLegEquiv (E n : ℕ) :
    (Σ e : ExternalInsertionTimedEvent E n, Fin (externalInsertionEventBlockSize E n e)) ≃
      OrderedExternalInsertionLeg E n where
  toFun
    | ⟨.inl e, _⟩ => .inl e
    | ⟨.inr v, l⟩ => .inr (⟨v, Finset.mem_univ v⟩, l)
  invFun
    | .inl e => ⟨.inl e, 0⟩
    | .inr (v, l) => ⟨.inr v.1, l⟩
  left_inv := by
    rintro ⟨e, l⟩
    cases e with
    | inl e =>
        have hl : l = 0 := Subsingleton.elim _ _
        subst l
        rfl
    | inr v => rfl
  right_inv := by
    rintro (e | ⟨v, l⟩)
    · rfl
    · rfl

private noncomputable def externalInsertionFixedEventSlotEquiv (E n : ℕ) :
    (Σ e : ExternalInsertionTimedEvent E n, Fin (externalInsertionEventBlockSize E n e)) ≃
      Fin (2 * (2 * n + E)) :=
  (externalInsertionEventBlockLegEquiv E n).trans
    ((finCongr (by simp)).trans
      (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n)))).symm

private theorem externalInsertionFixedEventSlotEquiv_inl_val {E n : ℕ}
    (e : Fin (2 * E)) (p : Fin 1) :
    (externalInsertionFixedEventSlotEquiv E n ⟨.inl e, p⟩).val = e.val := by
  change (externalInsertionExternalLeg E (Finset.univ : Finset (Fin n)) e).val = _
  exact externalInsertionExternalLeg_val E _ e

private theorem externalInsertionFixedEventSlotEquiv_inr_val {E n : ℕ}
    (v : Fin n) (p : Fin 4) :
    (externalInsertionFixedEventSlotEquiv E n ⟨.inr v, p⟩).val =
      2 * E + p.val + 4 * v.val := by
  change (externalInsertionInteractionLeg (E := E)
    (⟨v, Finset.mem_univ v⟩ : ↥(Finset.univ : Finset (Fin n))) p).val = _
  rw [externalInsertionInteractionLeg_val]
  rw [Combinatorics.univ_orderIsoOfFin_symm_val]

private noncomputable def externalInsertionFixedEventShuffle (E n : ℕ) :
    Combinatorics.FamilySlotShuffleTo (externalInsertionEventBlockSize E n)
      (2 * (2 * n + E)) where
  slotEquiv := externalInsertionFixedEventSlotEquiv E n
  strictMono := by
    intro e p q hpq
    cases e with
    | inl e =>
        have heq : q = p := Subsingleton.elim _ _
        subst q
        exact (lt_irrefl _ hpq).elim
    | inr v =>
        change (externalInsertionFixedEventSlotEquiv E n ⟨.inr v, p⟩).val <
          (externalInsertionFixedEventSlotEquiv E n ⟨.inr v, q⟩).val
        rw [externalInsertionFixedEventSlotEquiv_inr_val,
          externalInsertionFixedEventSlotEquiv_inr_val]
        have h : p.val < q.val := hpq
        omega

private theorem externalInsertionFixedEventShuffle_lt_iff {E n : ℕ}
    (a b : ExternalInsertionTimedEvent E n) (hab : a ≠ b)
    (p : Fin (externalInsertionEventBlockSize E n a))
    (q : Fin (externalInsertionEventBlockSize E n b)) :
    ((externalInsertionFixedEventShuffle E n).slotEquiv ⟨a, p⟩ <
        (externalInsertionFixedEventShuffle E n).slotEquiv ⟨b, q⟩) ↔
      externalInsertionTimedEventRank a < externalInsertionTimedEventRank b := by
  change (externalInsertionFixedEventSlotEquiv E n ⟨a, p⟩).val <
    (externalInsertionFixedEventSlotEquiv E n ⟨b, q⟩).val ↔ _
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          rw [externalInsertionFixedEventSlotEquiv_inl_val,
            externalInsertionFixedEventSlotEquiv_inl_val]
          simp [externalInsertionTimedEventRank]
      | inr b =>
          rw [externalInsertionFixedEventSlotEquiv_inl_val,
            externalInsertionFixedEventSlotEquiv_inr_val]
          have ha := a.isLt
          simp [externalInsertionTimedEventRank]; omega
  | inr a =>
      cases b with
      | inl b =>
          rw [externalInsertionFixedEventSlotEquiv_inr_val,
            externalInsertionFixedEventSlotEquiv_inl_val]
          have hb := b.isLt
          simp [externalInsertionTimedEventRank]; omega
      | inr b =>
          rw [externalInsertionFixedEventSlotEquiv_inr_val,
            externalInsertionFixedEventSlotEquiv_inr_val]
          have hne : a.val ≠ b.val := fun h => hab (congrArg Sum.inr (Fin.ext h))
          have hp : p.val < 4 := p.isLt
          have hq : q.val < 4 := q.isLt
          simp [externalInsertionTimedEventRank]; omega

private noncomputable def externalInsertionMixedEventShuffle {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Combinatorics.FamilySlotShuffleTo (externalInsertionEventBlockSize E n)
      (2 * (2 * n + E)) :=
  externalInsertionEventShuffleOfOrder (externalInsertionEventBlockSize E n)
    (externalInsertionMixedEventOrder externalTime σ) (by
      rw [Fintype.sum_sum_type]
      simp [externalInsertionEventBlockSize]
      omega)

private theorem externalInsertionMixedEventShuffle_slotEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (externalInsertionMixedEventShuffle externalTime σ).slotEquiv =
      (externalInsertionEventBlockLegEquiv E n).trans
        (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ).symm := by
  let order := externalInsertionMixedEventOrder externalTime σ
  let shuffle := externalInsertionMixedEventShuffle externalTime σ
  let block := externalInsertionEventBlockLegEquiv E n
  let atomic := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
  have horder : List.ofFn order = orderedExternalInsertionTimedEvents externalTime σ := by
    let events := orderedExternalInsertionTimedEvents externalTime σ
    have h : events.length = 2 * E + n := by
      simpa using (Fintype.card_congr
        (List.Nodup.getEquivOfForallMemList events
          (orderedExternalInsertionTimedEvents_nodup externalTime σ)
          (orderedExternalInsertionTimedEvents_all_mem externalTime σ)))
    change List.ofFn (fun p : Fin (2 * E + n) => events.get (Fin.cast h.symm p)) = events
    exact (List.ofFn_congr h events.get).symm.trans (List.ofFn_get events)
  have hblock (a : ExternalInsertionTimedEvent E n) :
      List.ofFn (fun l : Fin (externalInsertionEventBlockSize E n a) => block ⟨a, l⟩) =
        externalInsertionTimedEventAtomicLegs a := by
    cases a with
    | inl a => simp [block, externalInsertionEventBlockLegEquiv, externalInsertionTimedEventAtomicLegs,
        List.ofFn_succ]
    | inr a => rfl
  have hsize : (∑ i, externalInsertionEventBlockSize E n (order i)) = 2 * (2 * n + E) := by
    rw [Equiv.sum_comp order, Fintype.sum_sum_type]
    simp [externalInsertionEventBlockSize]
    omega
  let iso := Combinatorics.FiniteIndex.dependentBlockOrderIso
    (fun i => externalInsertionEventBlockSize E n (order i)) hsize
  have hlist : List.ofFn (fun p => block (shuffle.slotEquiv.symm p)) =
      List.ofFn atomic := by
    rw [← externalInsertionMixedTimeOrderedAtomicLegs_eq_ofFn]
    change List.ofFn (fun p => block ⟨order (ofLex (iso.toEquiv p)).1,
      (ofLex (iso.toEquiv p)).2⟩) =
      externalInsertionMixedTimeOrderedAtomicLegs externalTime σ
    calc
      _ = (List.ofFn fun i => List.ofFn (fun l => block ⟨order i, l⟩)).flatten :=
        Combinatorics.FiniteIndex.ofFn_dependentBlockOrderIso iso
          (fun i l => block ⟨order i, l⟩)
      _ = _ := by
        simp only [hblock, externalInsertionMixedTimeOrderedAtomicLegs,
          List.flatMap_def, ← horder, List.map_ofFn, Function.comp_def]
  have he : ∀ p, block (shuffle.slotEquiv.symm p) = atomic p :=
    congrFun (List.ofFn_injective hlist)
  apply Equiv.ext
  intro z
  change shuffle.slotEquiv z = atomic.symm (block z)
  apply atomic.injective
  rw [Equiv.apply_symm_apply, ← he, Equiv.symm_apply_apply]

private theorem externalInsertionMixedEventShuffle_position
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a : ExternalInsertionTimedEvent E n) (p : Fin (externalInsertionEventBlockSize E n a)) :
    (externalInsertionMixedEventShuffle externalTime σ).slotEquiv ⟨a, p⟩ =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (externalInsertionEventBlockLegEquiv E n ⟨a, p⟩) := by
  rw [externalInsertionMixedEventShuffle_slotEquiv]
  rfl

private theorem externalInsertionMixedEventShuffle_compare
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a b : ExternalInsertionTimedEvent E n) (hab : a ≠ b)
    (p : Fin (externalInsertionEventBlockSize E n a))
    (q : Fin (externalInsertionEventBlockSize E n b)) :
    (externalInsertionMixedEventShuffle externalTime σ).slotEquiv ⟨a, p⟩ <
      (externalInsertionMixedEventShuffle externalTime σ).slotEquiv ⟨b, q⟩ ↔
      (externalInsertionMixedEventOrder externalTime σ).symm a <
        (externalInsertionMixedEventOrder externalTime σ).symm b :=
  externalInsertionEventShuffleOfOrder_lt_iff
    (externalInsertionEventBlockSize E n)
    (externalInsertionMixedEventOrder externalTime σ) _ a b hab p q

/-- Relative mixed positions of distinct events do not depend on their
local atomic leg indices. -/
theorem externalInsertionMixedTimeOrderedAtomicLegPosition_interaction_lt_iff
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (v : Fin n) (a : OrderedExternalInsertionLeg E n)
    (hne : ∀ l : Fin 4, a ≠ Sum.inr (⟨v, Finset.mem_univ v⟩, l))
    (k l : Fin 4) :
    (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (Sum.inr (⟨v, Finset.mem_univ v⟩, k)) <
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a) ↔
    (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (Sum.inr (⟨v, Finset.mem_univ v⟩, l)) <
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a) := by
  obtain ⟨⟨event, p⟩, rfl⟩ := (externalInsertionEventBlockLegEquiv E n).surjective a
  have hne' : (Sum.inr v : ExternalInsertionTimedEvent E n) ≠ event := by
    intro h
    subst event
    exact hne p rfl
  have h₁ := externalInsertionMixedEventShuffle_compare externalTime σ
    (Sum.inr v) event hne' k p
  have h₂ := externalInsertionMixedEventShuffle_compare externalTime σ
    (Sum.inr v) event hne' l p
  rw [externalInsertionMixedEventShuffle_position,
    externalInsertionMixedEventShuffle_position] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The full mixed atomic permutation has the sign of the inversions among
the one-legged external events alone. Interactions contribute four consecutive
legs each, so every inversion involving an interaction block is even. This
holds for every time assignment, including ties. -/
theorem externalInsertionStandardToMixedAtomicPositionEquiv_sign
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) =
      (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
        if a.val < b.val ∧ externalTime a < externalTime b then 1 else 0) := by
  classical
  letI : BEq (ExternalInsertionTimedEvent E n) := instBEqOfDecidableEq
  let f := externalInsertionFixedEventShuffle E n
  let m := externalInsertionMixedEventShuffle externalTime σ
  have hrel : f.ambientRelabel m =
      externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ := by
    change (f.slotEquiv.symm.trans m.slotEquiv) = _
    rw [show m.slotEquiv = _ from externalInsertionMixedEventShuffle_slotEquiv externalTime σ]
    apply Equiv.ext
    intro i
    simp [f, externalInsertionFixedEventShuffle,
      externalInsertionFixedEventSlotEquiv, externalInsertionStandardToMixedAtomicPositionEquiv,
      Equiv.trans_apply]
    rfl
  rw [← hrel, externalInsertionEventShuffle_sign
    f m externalInsertionTimedEventRank
    (fun e => (orderedExternalInsertionTimedEvents externalTime σ).idxOf e)
    externalInsertionFixedEventShuffle_lt_iff
    (fun a b hab p q => externalInsertionEventShuffleOfOrder_lt_iff
      _ (externalInsertionMixedEventOrder externalTime σ) _ a b hab p q)
    (fun _ => rfl) (fun _ => by change 2 ∣ 4; decide)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a.val < b.val
  · have hne : (Sum.inl b : ExternalInsertionTimedEvent E n) ≠ Sum.inl a :=
      fun h => (ne_of_lt hab) (congrArg Fin.val (Sum.inl.inj h).symm)
    have hidx := (orderedExternalInsertionTimedEvents_pairwise externalTime σ).idxOf_lt_iff_of_ne
      (orderedExternalInsertionTimedEvents_all_mem externalTime σ (.inl b))
      (orderedExternalInsertionTimedEvents_all_mem externalTime σ (.inl a)) hne
    have hnot : ¬ b.val ≤ a.val := not_le_of_gt hab
    have htime :
        (orderedExternalInsertionTimedEvents externalTime σ).idxOf (.inl b) <
          (orderedExternalInsertionTimedEvents externalTime σ).idxOf (.inl a) ↔
          externalTime a < externalTime b := by
      rw [hidx, externalInsertionTimedEventBeforeOrEqual_iff]
      simp [externalInsertionTimedEventTime, externalInsertionTimedEventRank, hnot]
    simp [externalInsertionTimedEventRank, hab, htime]
  · simp [externalInsertionTimedEventRank, hab]

/-- The fixed flattened diagram position underlying a mixed-time atomic position. -/
noncomputable def externalInsertionMixedTimeAmbientPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (2 * n + E)) ≃
      Fin (2 * (2 * (Finset.univ : Finset (Fin n)).card + E)) :=
  (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ).symm.trans
    (finCongr (by simp))

/-- Unflattening the fixed ambient position underlying a mixed position recovers the canonical leg
identity stored at that mixed position. -/
theorem externalInsertionLegEquiv_mixedTimeAmbientPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * n + E))) :
    externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ p) =
      externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ p := by
  unfold externalInsertionMixedTimeAmbientPositionEquiv
    externalInsertionStandardToMixedAtomicPositionEquiv
  rw [← (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).apply_symm_apply
    (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ p)]
  apply congrArg (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n)))
  apply Fin.ext
  rfl


/-- Converting the mixed position of a canonical leg back to fixed order recovers
its flattened diagram position. -/
theorem externalInsertionMixedTimeAmbientPositionEquiv_legPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E n) :
    externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ leg) =
      (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).symm leg := by
  apply (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).injective
  rw [externalInsertionLegEquiv_mixedTimeAmbientPositionEquiv,
    externalInsertionMixedTimeOrderedAtomicLegEquiv_position, Equiv.apply_symm_apply]

/-- The canonical mixed atomic-leg enumeration is unchanged if every strict comparison
between external and interaction event times is unchanged. The fixed rank also resolves
all equal-time ties identically. -/
theorem externalInsertionMixedTimeOrderedAtomicLegEquiv_eq_of_comparisons
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ υ : Fin n → ℝ)
    (h : ∀ a b : ExternalInsertionTimedEvent E n,
      (externalInsertionTimedEventTime externalTime σ a <
        externalInsertionTimedEventTime externalTime σ b) ↔
      (externalInsertionTimedEventTime externalTime υ a <
        externalInsertionTimedEventTime externalTime υ b)) :
    externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ =
      externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime υ := by
  have hrel :
      externalInsertionTimedEventBeforeOrEqual externalTime σ =
        externalInsertionTimedEventBeforeOrEqual externalTime υ := by
    funext a b
    apply propext
    have heq := eq_iff_eq_of_lt_iff_lt_of_gt_iff_gt (h a b) (h b a)
    simp only [externalInsertionTimedEventBeforeOrEqual_iff]
    rw [h b a, heq]
  have hordered :
      orderedExternalInsertionTimedEvents externalTime σ =
        orderedExternalInsertionTimedEvents externalTime υ := by
    unfold orderedExternalInsertionTimedEvents
    rw [hrel]
  have hlegs :
      externalInsertionMixedTimeOrderedAtomicLegs externalTime σ =
        externalInsertionMixedTimeOrderedAtomicLegs externalTime υ :=
    congrArg (List.flatMap (externalInsertionTimedEventAtomicLegs (E := E) (n := n))) hordered
  apply Equiv.ext
  intro i
  unfold externalInsertionMixedTimeOrderedAtomicLegEquiv
  simp only [Equiv.trans_apply, List.Nodup.getEquivOfForallMemList_apply,
    List.get_eq_getElem, hlegs]
  rfl


/-- Relabeling interaction events by an arbitrary permutation preserves the
*stable* mixed-time comparison whenever distinct interaction vertices have
distinct times. External times may coincide with one another or with an
interaction time: the external-first tie-breaking rule is unaffected.

This is stronger than requiring all mixed-event times to be pairwise
distinct, and is exactly the property of a strict ordered Dyson chamber. -/
theorem externalInsertionTimedEventBeforeOrEqual_perm_iff
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ)
    (p : Equiv.Perm (Fin n))
    (a b : ExternalInsertionTimedEvent E n) :
    externalInsertionTimedEventBeforeOrEqual externalTime (σ ∘ p.symm)
        (Sum.map id p a) (Sum.map id p b) ↔
      externalInsertionTimedEventBeforeOrEqual externalTime σ a b := by
  have htime (event : ExternalInsertionTimedEvent E n) :
      externalInsertionTimedEventTime externalTime (σ ∘ p.symm)
          (Sum.map id p event) =
        externalInsertionTimedEventTime externalTime σ event := by
    cases event <;>
      simp [externalInsertionTimedEventTime]
  have hrank (a b : ExternalInsertionTimedEvent E n)
      (ht : externalInsertionTimedEventTime externalTime σ a =
        externalInsertionTimedEventTime externalTime σ b) :
      (externalInsertionTimedEventRank (Sum.map id p a) ≤
        externalInsertionTimedEventRank (Sum.map id p b)) ↔
      (externalInsertionTimedEventRank a ≤
        externalInsertionTimedEventRank b) := by
    cases a with
    | inl i =>
        cases b with
        | inl j => simp [externalInsertionTimedEventRank]
        | inr j =>
            have hi := i.isLt
            have hj := j.isLt
            have hpj := (p j).isLt
            simp [externalInsertionTimedEventRank]; omega
    | inr i =>
        cases b with
        | inl j =>
            have hj := j.isLt
            have hi := i.isLt
            have hpi := (p i).isLt
            simp [externalInsertionTimedEventRank]; omega
        | inr j =>
            have hij : i = j := hσ (by simpa [externalInsertionTimedEventTime] using ht)
            subst j
            simp
  simp only [externalInsertionTimedEventBeforeOrEqual_iff, htime]
  constructor
  · rintro (h | ⟨ht, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ht, (hrank a b ht).mp hr⟩
  · rintro (h | ⟨ht, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ht, (hrank a b ht).mpr hr⟩


/-- The *whole sorted event list* is transported by any interaction-slot
permutation, provided the interaction times are injective. Equal-time
external insertions remain allowed, including coincidences with vertices.
The proof uses pairwise sortedness and uniqueness of a fully enumerated
finite list, not an assumption about insertion sort implementation. -/
theorem orderedExternalInsertionTimedEvents_perm_slots
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ)
    (p : Equiv.Perm (Fin n)) :
    (orderedExternalInsertionTimedEvents externalTime σ).map (Sum.map id p) =
      orderedExternalInsertionTimedEvents externalTime (σ ∘ p.symm) := by
  classical
  let source := orderedExternalInsertionTimedEvents externalTime σ
  let target := orderedExternalInsertionTimedEvents externalTime (σ ∘ p.symm)
  let f : ExternalInsertionTimedEvent E n → ExternalInsertionTimedEvent E n :=
    Sum.map id p
  let rel :=
    externalInsertionTimedEventBeforeOrEqual externalTime (σ ∘ p.symm)
  have hPairwise : (source.map f).Pairwise rel := by
    rw [List.pairwise_map]
    exact (orderedExternalInsertionTimedEvents_pairwise externalTime σ).imp
      (fun {a b} hab =>
        (externalInsertionTimedEventBeforeOrEqual_perm_iff externalTime σ hσ p a b).2 hab)
  have hInj : Function.Injective f := by
    exact Sum.map_injective.mpr ⟨Function.injective_id, p.injective⟩
  have hNodup : (source.map f).Nodup :=
    List.Nodup.map hInj (orderedExternalInsertionTimedEvents_nodup externalTime σ)
  have hSubperm : List.Subperm (source.map f) target :=
    hNodup.subperm (fun event _ =>
      orderedExternalInsertionTimedEvents_all_mem externalTime (σ ∘ p.symm) event)
  have hTargetPairwise : target.Pairwise rel :=
    orderedExternalInsertionTimedEvents_pairwise externalTime (σ ∘ p.symm)
  have hSub : (source.map f).Sublist target :=
    List.sublist_of_subperm_of_pairwise
      (r := rel) hSubperm hPairwise hTargetPairwise
  have hLen : (source.map f).length = target.length := by
    simp only [List.length_map]
    exact (orderedExternalInsertionTimedEvents_perm externalTime σ).length_eq.trans
      (orderedExternalInsertionTimedEvents_perm externalTime (σ ∘ p.symm)).length_eq.symm
  exact hSub.eq_of_length hLen


/-- On injective interaction-time assignments, the entire *mixed-time
atomic leg list* is relabeled pointwise by the vertex permutation.
The four atomic legs within each vertex remain consecutive and retain
their local order. This includes external-time coincidences. -/
theorem externalInsertionMixedTimeOrderedAtomicLegs_perm_slots
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ)
    (p : Equiv.Perm (Fin n)) :
    (externalInsertionMixedTimeOrderedAtomicLegs externalTime σ).map
        (orderedExternalInsertionLegMap id p) =
      externalInsertionMixedTimeOrderedAtomicLegs externalTime (σ ∘ p.symm) := by
  calc
    _ =
        ((orderedExternalInsertionTimedEvents externalTime σ).map
          (Sum.map id p)).flatMap externalInsertionTimedEventAtomicLegs := by
      simp only [externalInsertionMixedTimeOrderedAtomicLegs,
        List.map_flatMap, List.flatMap_map, externalInsertionTimedEventAtomicLegs_map]
    _ = _ := by
      rw [orderedExternalInsertionTimedEvents_perm_slots externalTime σ hσ p]
      rfl


/-- Pointwise covariance of the **actual** mixed-time position-to-leg
equivalence. Every position retains the same physical field under
relabeling, with its vertex identifier renamed by `p`. -/
theorem externalInsertionMixedTimeOrderedAtomicLegEquiv_perm_slots
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ)
    (p : Equiv.Perm (Fin n))
    (i : Fin (2 * (2 * n + E))) :
    externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ p.symm) i =
      orderedExternalInsertionLegMap id p
        (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ i) := by
  have hlist :
      List.ofFn (fun i : Fin (2 * (2 * n + E)) =>
        orderedExternalInsertionLegMap id p
          (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ i)) =
      List.ofFn (externalInsertionMixedTimeOrderedAtomicLegEquiv
        externalTime (σ ∘ p.symm)) := by
    simpa only [externalInsertionMixedTimeOrderedAtomicLegs_eq_ofFn,
      List.map_ofFn, Function.comp_def] using
        (externalInsertionMixedTimeOrderedAtomicLegs_perm_slots externalTime σ hσ p)
  exact (congrFun (List.ofFn_injective hlist) i).symm

/-! ## Two even bilinear insertions

The two elementary legs of each bilinear share a time. Stable ordering keeps
them adjacent, with their internal order unchanged, even when an interaction
vertex has the same time. The four-field order is obtained by expanding the
two composite events, not by treating a bilinear as an odd field.
-/

/-- The four external times of two bilinears in fixed creation-annihilation order. -/
def pairedExternalTimes (τ τ' : ℝ) : Fin 4 → ℝ :=
  fun e => if e.val < 2 then τ else τ'

/-- Expand a composite external event into its two fixed elementary events;
interaction events remain single full quartic vertices. -/
def pairedExternalEventBlock {n : ℕ} :
    ExternalInsertionTimedEvent 1 n → List (ExternalInsertionTimedEvent 2 n)
  | .inl e => if e = 0 then [.inl 0, .inl 1] else [.inl 2, .inl 3]
  | .inr v => [.inr v]

/-- Expanding time-local contiguous blocks commutes with stable imaginary-time
ordering. The source event type and block lengths are arbitrary: the owner
map must preserve the canonical rank order, and each block retains its own
canonical order. No parity or interaction-arity assumption is used. -/
theorem orderedExternalInsertionTimedEvents_eq_flatMap_of_monotone
    {ι : Type*} {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (time : ι → ℝ) (rank : ι → ℕ) (hrank : Function.Injective rank)
    (events : List ι) (hn : events.Nodup) (hall : ∀ a, a ∈ events)
    (hs : events.Pairwise (fun a b =>
      time b < time a ∨ (time a = time b ∧ rank a ≤ rank b)))
    (owner : ExternalInsertionTimedEvent E n → ι)
    (block : ι → List (ExternalInsertionTimedEvent E n))
    (hmem : ∀ a x, x ∈ block a ↔ owner x = a)
    (htime : ∀ x, externalInsertionTimedEventTime externalTime σ x = time (owner x))
    (hmono : ∀ x y, externalInsertionTimedEventRank x ≤ externalInsertionTimedEventRank y →
      rank (owner x) ≤ rank (owner y))
    (hwithin : ∀ a, (block a).Pairwise (fun x y =>
      externalInsertionTimedEventRank x < externalInsertionTimedEventRank y)) :
    orderedExternalInsertionTimedEvents externalTime σ = events.flatMap block := by
  classical
  have hblock (a : ι) : (block a).Nodup :=
    (hwithin a).imp (fun h hxy => (ne_of_lt h) (congrArg externalInsertionTimedEventRank hxy))
  have hdisjoint (a b : ι) (hne : a ≠ b) : List.Disjoint (block a) (block b) := by
    intro x hx hy
    exact hne (((hmem a x).1 hx).symm.trans ((hmem b x).1 hy))
  have hlocal (a : ι) :
      (block a).Pairwise (externalInsertionTimedEventBeforeOrEqual externalTime σ) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    have hi := (hmem a _).1 (List.get_mem (block a) i)
    have hj := (hmem a _).1 (List.get_mem (block a) j)
    rw [externalInsertionTimedEventBeforeOrEqual_iff, htime, htime, hi, hj]
    exact Or.inr ⟨rfl, ((hwithin a).rel_get_of_lt hij).le⟩
  have hcross (a b : ι) (hne : a ≠ b)
      (hab : time b < time a ∨ (time a = time b ∧ rank a ≤ rank b))
      (x y : ExternalInsertionTimedEvent E n) (hx : x ∈ block a) (hy : y ∈ block b) :
      externalInsertionTimedEventBeforeOrEqual externalTime σ x y := by
    have hax := (hmem a x).1 hx
    have hby := (hmem b y).1 hy
    rw [externalInsertionTimedEventBeforeOrEqual_iff, htime x, htime y, hax, hby]
    rcases hab with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hnot
      have h := hmono y x (le_of_lt (lt_of_not_ge hnot))
      rw [hby, hax] at h
      exact hne (hrank (le_antisymm hle h))
  have hsorted : (events.flatMap block).Pairwise
      (externalInsertionTimedEventBeforeOrEqual externalTime σ) :=
    List.pairwise_flatMap.mpr
      ⟨fun a _ => hlocal a,
        List.Pairwise.imp₂ (fun a b hab hne x hx y hy => hcross a b hne hab x y hx hy) hs hn⟩
  have hflatN : (events.flatMap block).Nodup := by
    rw [List.nodup_flatMap]
    exact ⟨fun a _ => hblock a,
      hn.pairwise_of_forall_ne (fun _ _ _ _ hne => hdisjoint _ _ hne)⟩
  have hsub : List.Subperm (orderedExternalInsertionTimedEvents externalTime σ)
      (events.flatMap block) :=
    (orderedExternalInsertionTimedEvents_nodup externalTime σ).subperm (fun x _ =>
      List.mem_flatMap.mpr ⟨owner x, hall _, (hmem _ _).2 rfl⟩)
  have hrev : List.Subperm (events.flatMap block)
      (orderedExternalInsertionTimedEvents externalTime σ) :=
    hflatN.subperm (fun x _ => orderedExternalInsertionTimedEvents_all_mem externalTime σ x)
  exact List.Perm.eq_of_pairwise' (orderedExternalInsertionTimedEvents_pairwise externalTime σ)
    hsorted (hsub.antisymm hrev)

/-- Two bilinear insertions are the two-leg specialization of stable ordering
of contiguous time-local blocks. -/
theorem orderedExternalInsertionTimedEvents_paired {n : ℕ}
    (τ τ' : ℝ) (σ : Fin n → ℝ) :
    orderedExternalInsertionTimedEvents (E := 2) (pairedExternalTimes τ τ') σ =
      (orderedExternalInsertionTimedEvents (E := 1)
        (fun e => if e = 0 then τ else τ') σ).flatMap pairedExternalEventBlock := by
  classical
  let times : Fin 2 → ℝ := fun e => if e = 0 then τ else τ'
  let owner : ExternalInsertionTimedEvent 2 n → ExternalInsertionTimedEvent 1 n
    | .inl e => .inl (if e.val < 2 then 0 else 1)
    | .inr v => .inr v
  refine orderedExternalInsertionTimedEvents_eq_flatMap_of_monotone
    (ι := ExternalInsertionTimedEvent 1 n) (E := 2)
    (pairedExternalTimes τ τ') σ (externalInsertionTimedEventTime (E := 1) times σ)
    (externalInsertionTimedEventRank (E := 1) (n := n))
    (fun _ _ h =>
      (finSumFinEquiv : ExternalInsertionTimedEvent 1 n ≃ Fin (2 + n)).injective (Fin.ext h))
    (orderedExternalInsertionTimedEvents (E := 1) times σ)
    (orderedExternalInsertionTimedEvents_nodup (E := 1) times σ)
    (orderedExternalInsertionTimedEvents_all_mem (E := 1) times σ)
    (by
      apply (orderedExternalInsertionTimedEvents_pairwise (E := 1) times σ).imp
      intro a b h
      exact (externalInsertionTimedEventBeforeOrEqual_iff (E := 1) times σ a b).1 h)
    owner pairedExternalEventBlock ?_ ?_ ?_ ?_
  · intro a x
    cases a with
    | inl a =>
      cases x with
      | inl x => fin_cases a <;> fin_cases x <;> simp [pairedExternalEventBlock, owner]
      | inr x => fin_cases a <;> simp [pairedExternalEventBlock, owner]
    | inr a =>
      cases x <;> simp [pairedExternalEventBlock, owner]
  · intro x
    cases x with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        fin_cases x <;> fin_cases y <;>
          simp [externalInsertionTimedEventRank, owner] at h ⊢
      | inr y => fin_cases x <;> simp [externalInsertionTimedEventRank, owner] <;> omega
    | inr x =>
      cases y with
      | inl y =>
        fin_cases y <;> simp [externalInsertionTimedEventRank] at h <;> omega
      | inr y =>
        simp [externalInsertionTimedEventRank, owner] at h ⊢
        omega
  · intro a
    cases a with
    | inl a =>
      fin_cases a
      · have h : Fin.castAdd n (0 : Fin 4) < Fin.castAdd n (1 : Fin 4) := by
          change (0 : ℕ) < 1
          decide
        simpa [pairedExternalEventBlock, externalInsertionTimedEventRank] using h
      · have h : Fin.castAdd n (2 : Fin 4) < Fin.castAdd n (3 : Fin 4) := by
          change (2 : ℕ) < 3
          decide
        simpa [pairedExternalEventBlock, externalInsertionTimedEventRank] using h
    | inr v => simp [pairedExternalEventBlock]

/-- Time-local composite sources of even fermionic parity have no overall
exchange sign. A monotone owner map describes consecutive external blocks;
the times are constant on each block. Interactions already have even arity.
This includes empty blocks and arbitrary equal-time ties. -/
theorem externalInsertionStandardToMixedAtomicPositionEquiv_sign_of_even_blocks
    {ι : Type*} [LinearOrder ι] [Finite ι] {E n : ℕ}
    (owner : Fin (2 * E) → ι) (hmono : Monotone owner)
    (hcard : ∀ v, 2 ∣ Fintype.card {a // owner a = v})
    (time : ι → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (externalInsertionStandardToMixedAtomicPositionEquiv
      (E := E) (time ∘ owner) σ) = 1 := by
  classical
  have hcmp (a b : Fin (2 * E)) :
      (a.val < b.val ∧ time (owner a) < time (owner b)) ↔
        (owner a < owner b ∧ time (owner a) < time (owner b)) := by
    constructor
    · rintro ⟨hab, ht⟩
      exact ⟨lt_of_le_of_ne (hmono (show a ≤ b from le_of_lt (show a < b from hab)))
        (fun h => (ne_of_lt ht) (congrArg time h)), ht⟩
    · rintro ⟨hab, ht⟩
      exact ⟨show a < b from lt_of_not_ge (fun h => (not_lt_of_ge (hmono h)) hab), ht⟩
  have hdiv : 2 ∣ ∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
      if a.val < b.val ∧ time (owner a) < time (owner b) then 1 else 0 := by
    simp_rw [hcmp]
    refine Finset.dvd_sum fun a _ => ?_
    refine Fintype.dvd_sum_equiv_sigma_of_dvd_card (Equiv.sigmaFiberEquiv owner).symm
      (fun b => if owner a < owner b ∧ time (owner a) < time (owner b) then 1 else 0)
      ?_ hcard
    intro b c h
    change owner b = owner c at h
    rw [h]
  rw [externalInsertionStandardToMixedAtomicPositionEquiv_sign]
  change (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
    if a.val < b.val ∧ time (owner a) < time (owner b) then 1 else 0) = _
  rw [Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) _, Nat.mod_eq_zero_of_dvd hdiv, pow_zero]

/-- Bilinear insertions are the two-block specialization of even-source parity. -/
theorem externalInsertionStandardToMixedAtomicPositionEquiv_sign_paired
    {n : ℕ} (τ τ' : ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (externalInsertionStandardToMixedAtomicPositionEquiv
      (E := 2) (pairedExternalTimes τ τ') σ) = 1 := by
  have ht : pairedExternalTimes τ τ' =
      (fun e : Fin 2 => if e = 0 then τ else τ') ∘
        (fun e : Fin 4 => if e.val < 2 then (0 : Fin 2) else 1) := by
    funext e
    fin_cases e <;> rfl
  rw [ht]
  exact externalInsertionStandardToMixedAtomicPositionEquiv_sign_of_even_blocks
    (E := 2) (fun e => if e.val < 2 then (0 : Fin 2) else 1)
    (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro v; fin_cases v <;> decide)
    (fun e => if e = 0 then τ else τ') σ

/-- At two external insertions, the full atomic permutation reverses sign
exactly when the two external fields are exchanged. Interaction times,
including all equal-time ties, impose no further sign. -/
theorem externalInsertionStandardToMixedAtomicPositionEquiv_sign_twoPoint
    {n : ℕ} (τ τ' : ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign
        (externalInsertionStandardToMixedAtomicPositionEquiv
          (E := 1) (twoPointExternalTimes τ τ') σ) =
      (if τ < τ' then (-1 : ℤˣ) else 1) := by
  classical
  rw [externalInsertionStandardToMixedAtomicPositionEquiv_sign]
  change (-1 : ℤˣ) ^ (∑ a : Fin 2, ∑ b : Fin 2,
    if a.val < b.val ∧ twoPointExternalTimes τ τ' a < twoPointExternalTimes τ τ' b
    then 1 else 0) = _
  simp only [Fin.sum_univ_two]
  by_cases h : τ < τ' <;> simp [h]


/-! ## Time-labelled fields on mixed atomic legs -/

open Combinatorics

variable {Mode : Type*}

/-- Time-labelled field carried by one canonical external-insertion leg. -/
def orderedExternalInsertionLegField {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    OrderedExternalInsertionLeg E n → TimedField Mode
  | .inl e => ⟨externalTime e, externalLabel e⟩
  | .inr leg => ⟨σ leg.1.1, Common.quarticLocalLeg (q leg.1.1) leg.2⟩

/-- Mixed-time atomic field family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def externalInsertionMixedTimeOrderedAtomicFieldFamily {E n : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Fin (2 * (2 * n + E)) → TimedField Mode :=
  fun p => orderedExternalInsertionLegField externalLabel externalTime q σ
    (externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ p)

/-- Relabeling external and interaction slots preserves the concrete time-labelled field
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the field, not a permutation sign. -/
theorem orderedExternalInsertionLegField_map
    {E₁ E₂ m n : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (leg : OrderedExternalInsertionLeg E₁ m) :
    orderedExternalInsertionLegField
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      orderedExternalInsertionLegField externalLabel externalTime q σ
        (orderedExternalInsertionLegMap fExternal fInteraction leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

/-- Relabeling the interaction slots together with their times and labels leaves
the mixed-time field family unchanged when the interaction times are injective.
The external-first tie convention still allows equal external and interaction times. -/
theorem externalInsertionMixedTimeOrderedAtomicFieldFamily_perm_slots
    {E n : ℕ} (externalLabel : Fin (2 * E) → FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) (p : Equiv.Perm (Fin n)) :
    externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime
        (q ∘ p.symm) (σ ∘ p.symm) =
      externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ := by
  funext i
  simp only [externalInsertionMixedTimeOrderedAtomicFieldFamily]
  rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_perm_slots externalTime σ hσ p i]
  cases externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ i with
  | inl a => rfl
  | inr pair =>
      rcases pair with ⟨⟨v, hv⟩, l⟩
      simp [orderedExternalInsertionLegMap, orderedExternalInsertionLegField]

end Common
end SecondQuantization
