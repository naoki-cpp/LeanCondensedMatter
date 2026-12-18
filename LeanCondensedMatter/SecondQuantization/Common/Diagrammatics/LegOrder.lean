import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Stable leg order and exchange parity for even-width diagrams

Expand a stable event order into one leg per source and `2 * r` legs per interaction. The same
block shuffle supplies the positions and the permutation sign. External times may tie
with each other or with interactions; equal-time slots retain their canonical order.
-/

namespace SecondQuantization.Common

open Combinatorics

/-- At order zero, two external events are sorted by time, with the first event
retaining priority at equal times. -/
theorem stableEventOrder_two_zero (τ τ' : ℝ) (σ : Fin 0 → ℝ) :
    stableEventOrder (m := 2) (twoPointExternalTimes τ τ') σ =
      if τ < τ' then [Sum.inl 1, Sum.inl 0] else [Sum.inl 0, Sum.inl 1] := by
  classical
  have hrel : eventPrecedes (m := 2) (twoPointExternalTimes τ τ')
      σ (Sum.inl 0) (Sum.inl 1) ↔ ¬ τ < τ' :=
    eventPrecedes_iff_of_rank (m := 2) _ σ _ _ (by decide)
  rw [stableEventOrder_of_antitone _ σ (fun i => i.elim0)]
  change List.orderedInsert (eventPrecedes (m := 2)
    (twoPointExternalTimes τ τ') σ) (.inl 0) [.inl 1] = _
  by_cases h : τ < τ' <;> simp [hrel, h]

variable {E₁ E₂ m n r : ℕ}

open Combinatorics.VertexDiagram (singletonBlockSize singletonBlockLegEquiv)

private theorem eventBlockSize_sum (E n : ℕ) :
    (∑ e : Fin (2 * E) ⊕ Fin n, singletonBlockSize (2 * r) e) = 2 * (r * n + E) := by
  rw [Fintype.sum_sum_type]
  simp [singletonBlockSize] <;> ring

/-- Only the order isomorphism interface is used; keep its finite enumeration
opaque so downstream proofs do not unfold the sorting implementation. -/
private noncomputable opaque eventBlockSlots {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (r * n + E)) ≃o Lex (Σ i : Fin (2 * E + n),
      Fin (singletonBlockSize (2 * r) (stableEventEquiv externalTime σ i))) :=
  Combinatorics.FiniteIndex.dependentBlockOrderIso _
    ((Equiv.sum_comp (stableEventEquiv externalTime σ) _).trans
      (eventBlockSize_sum (r := r) E n))

private noncomputable def eventBlockShuffle {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Combinatorics.FamilySlotShuffleTo (singletonBlockSize (A := Fin (2 * E)) (B := Fin n) (2 * r))
      (2 * (r * n + E)) :=
  Combinatorics.FamilySlotShuffleTo.ofBlockOrder (singletonBlockSize (2 * r))
    (stableEventEquiv externalTime σ) (eventBlockSlots (r := r) externalTime σ)

/-- Exact bijection from mixed-time atomic positions to canonical legs. The
ordered-block shuffle determines the positions used both here and in parity
computations; no second order is chosen from the atomic leg list. -/
noncomputable def timeOrderedLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (r * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin (2 * r)) :=
  (eventBlockShuffle (r := r) externalTime σ).slotEquiv.symm.trans
    (singletonBlockLegEquiv (2 * r))

/-- Atomic legs in the same local coordinates as the event shuffle. -/
def eventLegs {E n : ℕ} (e : (Fin (2 * E) ⊕ Fin n)) :
    List (Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :=
  List.ofFn fun l => singletonBlockLegEquiv (2 * r) ⟨e, l⟩

/-- Expanding a single event commutes with relabeling its slots, independently of times or ties. -/
private theorem map_eventLegs
    (f : Fin (2 * E₁) → Fin (2 * E₂)) (g : Fin m → Fin n)
    (e : Fin (2 * E₁) ⊕ Fin m) :
    (eventLegs (r := r) e).map (Sum.map f (Prod.map g id)) = eventLegs (r := r) (Sum.map f g e) := by
  cases e <;> rw [eventLegs, List.map_ofFn] <;> rfl

/-- Enumerating the mixed-position equivalence expands each event in stable order,
without choosing a second order on atomic legs. -/
theorem ofFn_timeOrderedLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    List.ofFn (timeOrderedLegEquiv (r := r) externalTime σ) =
      (stableEventOrder externalTime σ).flatMap (eventLegs (r := r)) := by
  let order := stableEventEquiv externalTime σ
  let iso := eventBlockSlots (r := r) externalTime σ
  let block := singletonBlockLegEquiv (A := Fin (2 * E)) (B := Fin n) (2 * r)
  change List.ofFn (fun p => block ⟨order (ofLex (iso.toEquiv p)).1,
    (ofLex (iso.toEquiv p)).2⟩) = _
  rw [Combinatorics.FiniteIndex.ofFn_dependentBlockOrderIso iso (fun i l => block ⟨order i, l⟩),
    ← ofFn_stableEventEquiv, List.flatMap_def, List.map_ofFn]
  rfl

/-- The mixed position occupied by a canonical external-insertion leg identity. -/
noncomputable def timeOrderedLegPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) : Fin (2 * (r * n + E)) :=
  (timeOrderedLegEquiv (r := r) externalTime σ).symm leg

@[simp]
theorem timeOrderedLegEquiv_position {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :
    timeOrderedLegEquiv (r := r) externalTime σ
        (timeOrderedLegPosition (r := r) externalTime σ leg) = leg :=
  (timeOrderedLegEquiv (r := r) externalTime σ).apply_symm_apply leg

/-- Reading off the mixed positions along the atomic list gives a strictly
increasing sequence. This order restricts to every sublist. -/
private theorem pairwise_legPosition
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    ((stableEventOrder externalTime σ).flatMap (eventLegs (r := r))).Pairwise (fun a b =>
      timeOrderedLegPosition (r := r) externalTime σ a <
      timeOrderedLegPosition (r := r) externalTime σ b) := by
  rw [← ofFn_timeOrderedLegEquiv, List.pairwise_ofFn]
  intro i j hij
  simpa only [timeOrderedLegPosition,
    Equiv.symm_apply_apply] using hij

/-- A time-preserving slot injection need only preserve canonical ranks *within*
each tie. Its atomic positions then form an increasing subsequence, even if
the slot map itself is not increasing. -/
private theorem timeOrderedLegPosition_reindex
    {f : Fin (2 * E₁) → Fin (2 * E₂)} {g : Fin m → Fin n}
    {t : Fin (2 * E₁) → ℝ} {τ : Fin m → ℝ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ)
    (ht : externalTime ∘ f = t) (hτ : σ ∘ g = τ)
    (htie : ∀ a b, Sum.elim t τ a = Sum.elim t τ b →
      eventRank a ≤ eventRank b →
      eventRank (Sum.map f g a) ≤
        eventRank (Sum.map f g b)) :
    StrictMono (fun p => timeOrderedLegPosition (r := r) externalTime σ
      (Sum.map f (Prod.map g id) (timeOrderedLegEquiv (r := r) t τ p))) := by
  have htime (a : Fin (2 * E₁) ⊕ Fin m) :
      Sum.elim externalTime σ (Sum.map f g a) = Sum.elim t τ a := by
    cases a
    · exact congrFun ht _
    · exact congrFun hτ _
  have horder (a b) : eventPrecedes t τ a b →
      eventPrecedes externalTime σ (Sum.map f g a) (Sum.map f g b) := by
    simp only [eventPrecedes_iff, htime]
    exact Or.imp_right (fun h => ⟨h.1, htie a b h.1 h.2⟩)
  have hn := (stableEventOrder_nodup t τ).map (Sum.map_injective.mpr ⟨hf, hg⟩)
  have hs := List.sublist_of_subperm_of_pairwise
    (hn.subperm fun e _ => stableEventOrder_all_mem externalTime σ e)
    ((stableEventOrder_pairwise t τ).map (Sum.map f g) horder)
    (stableEventOrder_pairwise externalTime σ)
  have h := (pairwise_legPosition (r := r) externalTime σ).sublist
    (hs.flatMap (eventLegs (r := r)))
  have hmap := List.map_ofFn (f := timeOrderedLegEquiv (r := r) t τ) (g := Sum.map f (Prod.map g id))
  rw [ofFn_timeOrderedLegEquiv, List.map_flatMap] at hmap
  simp only [List.flatMap_map] at h
  simp only [map_eventLegs] at hmap
  rw [hmap, List.pairwise_ofFn] at h
  exact h

/-- Increasing reindexings of the external and interaction slots embed the local mixed atomic
positions strictly monotonically into the ambient mixed atomic order. -/
theorem timeOrderedLegPosition_map_strictMono
    {fExternal : Fin (2 * E₁) → Fin (2 * E₂)}
    {fInteraction : Fin m → Fin n}
    (hExternal : StrictMono fExternal) (hInteraction : StrictMono fInteraction)
    (externalTime : Fin (2 * E₂) → ℝ) (σ : Fin n → ℝ) :
    StrictMono (fun p : Fin (2 * (r * m + E₁)) =>
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map fExternal (Prod.map fInteraction id)
          (timeOrderedLegEquiv (r := r)
            (externalTime ∘ fExternal) (σ ∘ fInteraction) p))) := by
  exact timeOrderedLegPosition_reindex (r := r)
    hExternal.injective hInteraction.injective externalTime σ rfl rfl
    (fun a b _ => (Combinatorics.finSumFinEquiv_map_val_le_iff hExternal hInteraction a b).2)

/-- On an ordered vacuum-only time chamber, the canonical even-width leg order
agrees with mixed-time atomic positions. -/
theorem timeOrderedLegPosition_zero_strictMono_of_strictAnti
    {n : ℕ} (σ : Fin n → ℝ) (hσ : StrictAnti σ) :
    StrictMono (fun q : Fin (2 * (r * n)) =>
      timeOrderedLegPosition (r := r) (E := 0)
        (Fin.elim0 : Fin 0 → ℝ) σ
        (Sum.inr
          ((Combinatorics.FiniteIndex.evenBlockEquiv r n q).1,
            (Combinatorics.FiniteIndex.evenBlockEquiv r n q).2))) := by
  have h := pairwise_legPosition (r := r)
    (E := 0) (Fin.elim0 : Fin 0 → ℝ) σ
  rw [stableEventOrder_of_antitone _ σ hσ.antitone,
    List.ofFn_zero, List.foldr_nil, List.flatMap_def, List.map_ofFn] at h
  let g : Fin n → Fin (2 * r) → Fin 0 ⊕ (Fin n × Fin (2 * r)) := fun i j => Sum.inr (i, j)
  change (List.ofFn fun i => List.ofFn (g i)).flatten.Pairwise _ at h
  rw [← Combinatorics.FiniteIndex.ofFn_blockEquiv (show 2 * (r * n) = n * (2 * r) by ac_rfl) g,
    List.pairwise_ofFn] at h
  exact h

/-- Permutation from the fixed flattened diagram-leg order to mixed-time atomic positions. -/
noncomputable def legOrderPerm {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm (Fin (2 * (r * n + E))) :=
  (finCongr (by simp)).trans
    ((Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n).trans
      (timeOrderedLegEquiv (r := r) externalTime σ).symm)

/-! ## Event-block permutation parity for singleton external and even interaction events -/

private noncomputable def fixedEventSlotEquiv (E n : ℕ) :
    (Σ e : (Fin (2 * E) ⊕ Fin n), Fin (singletonBlockSize (2 * r) e)) ≃
      Fin (2 * (r * n + E)) :=
  (singletonBlockLegEquiv (2 * r)).trans
    ((finCongr (by simp)).trans
      (Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n)).symm

private theorem fixedEventSlotEquiv_inl_val {E n : ℕ}
    (e : Fin (2 * E)) (p : Fin 1) :
    (fixedEventSlotEquiv (r := r) E n ⟨.inl e, p⟩).val = e.val := by
  change (Combinatorics.FiniteIndex.singletonIndex (r := r) E (Finset.univ : Finset (Fin n)) e).val = _
  exact Combinatorics.FiniteIndex.singletonIndex_val E _ e

private theorem fixedEventSlotEquiv_inr_val {E n : ℕ}
    (v : Fin n) (p : Fin (2 * r)) :
    (fixedEventSlotEquiv (r := r) E n ⟨.inr v, p⟩).val =
      2 * E + p.val + (2 * r) * v.val := by
  change (Combinatorics.FiniteIndex.blockIndex (r := r) (E := E)
    (⟨v, Finset.mem_univ v⟩ : ↥(Finset.univ : Finset (Fin n))) p).val = _
  rw [Combinatorics.FiniteIndex.blockIndex_val]
  rw [Combinatorics.univ_orderIsoOfFin_symm_val]

private theorem fixedEventSlotEquiv_lt_iff {E n : ℕ}
    (a b : Fin (2 * E) ⊕ Fin n)
    (p : Fin (singletonBlockSize (2 * r) a)) (q : Fin (singletonBlockSize (2 * r) b)) :
    fixedEventSlotEquiv (r := r) E n ⟨a, p⟩ <
      fixedEventSlotEquiv (r := r) E n ⟨b, q⟩ ↔
      eventRank a < eventRank b ∨
        (a = b ∧ p.val < q.val) := by
  change (fixedEventSlotEquiv (r := r) E n ⟨a, p⟩).val <
    (fixedEventSlotEquiv (r := r) E n ⟨b, q⟩).val ↔ _
  rcases a with a | a <;> rcases b with b | b
  · simp [fixedEventSlotEquiv_inl_val, eventRank, Fin.ext_iff] <;> omega
  · simp [fixedEventSlotEquiv_inl_val, fixedEventSlotEquiv_inr_val,
      eventRank, Fin.ext_iff] <;> omega
  · simp [fixedEventSlotEquiv_inl_val, fixedEventSlotEquiv_inr_val,
      eventRank, Fin.ext_iff] <;> omega
  · rw [fixedEventSlotEquiv_inr_val, fixedEventSlotEquiv_inr_val,
      Nat.add_assoc, Nat.add_assoc, Nat.add_lt_add_iff_left,
      FiniteIndex.local_add_block_mul_lt_iff a b p q]
    simp [eventRank, Fin.ext_iff] <;> omega

private noncomputable def fixedEventShuffle (E n : ℕ) :
    Combinatorics.FamilySlotShuffleTo (singletonBlockSize (A := Fin (2 * E)) (B := Fin n) (2 * r))
      (2 * (r * n + E)) where
  slotEquiv := fixedEventSlotEquiv (r := r) E n
  strictMono := fun e _ _ h =>
    (fixedEventSlotEquiv_lt_iff (r := r) e e _ _).2 (.inr ⟨rfl, h⟩)

private theorem eventBlockShuffle_compare
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (a b : Fin (2 * E) ⊕ Fin n) (hab : a ≠ b)
    (p : Fin (singletonBlockSize (2 * r) a)) (q : Fin (singletonBlockSize (2 * r) b)) :
    (eventBlockShuffle (r := r) externalTime σ).slotEquiv ⟨a, p⟩ <
      (eventBlockShuffle (r := r) externalTime σ).slotEquiv ⟨b, q⟩ ↔
      eventKey externalTime σ a <
        eventKey externalTime σ b := by
  let order := stableEventEquiv externalTime σ
  have hs := stableEventOrder_pairwise externalTime σ
  rw [← ofFn_stableEventEquiv, List.pairwise_ofFn] at hs
  have hmono : StrictMono (eventKey externalTime σ ∘ order) := by
    intro i j hij
    exact lt_of_le_of_ne (hs hij) ((eventKey_injective externalTime σ).ne
      (order.injective.ne (ne_of_lt hij)))
  refine (Combinatorics.FamilySlotShuffleTo.ofBlockOrder_lt_iff (singletonBlockSize (2 * r))
    order (eventBlockSlots (r := r) externalTime σ) a b hab p q).trans ?_
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    (hmono.lt_iff_lt (a := order.symm a) (b := order.symm b)).symm

/-- Relative mixed positions of distinct events do not depend on their
local atomic leg indices. -/
theorem timeOrderedLegPosition_interaction_lt_iff
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (v : Fin n) (a : Fin (2 * E) ⊕ (Fin n × Fin (2 * r)))
    (hne : ∀ l : Fin (2 * r), a ≠ Sum.inr (v, l))
    (k l : Fin (2 * r)) :
    (timeOrderedLegPosition (r := r) externalTime σ
      (Sum.inr (v, k)) <
        timeOrderedLegPosition (r := r) externalTime σ a) ↔
    (timeOrderedLegPosition (r := r) externalTime σ
      (Sum.inr (v, l)) <
        timeOrderedLegPosition (r := r) externalTime σ a) := by
  obtain ⟨⟨event, p⟩, rfl⟩ := (singletonBlockLegEquiv (2 * r)).surjective a
  have hne' : (Sum.inr v : (Fin (2 * E) ⊕ Fin n)) ≠ event := by
    intro h
    subst event
    exact hne p rfl
  have h₁ := eventBlockShuffle_compare (r := r) externalTime σ
    (Sum.inr v) event hne' k p
  have h₂ := eventBlockShuffle_compare (r := r) externalTime σ
    (Sum.inr v) event hne' l p
  let pos := timeOrderedLegPosition (r := r) externalTime σ
  let block := singletonBlockLegEquiv (A := Fin (2 * E)) (B := Fin n) (2 * r)
  change pos (block ⟨.inr v, k⟩) < pos (block ⟨event, p⟩) ↔
    pos (block ⟨.inr v, l⟩) < pos (block ⟨event, p⟩)
  simp only [pos, block, timeOrderedLegPosition,
    timeOrderedLegEquiv, Equiv.symm_trans, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  exact h₁.trans h₂.symm

/-- The full mixed atomic permutation has the sign of the inversions among
the one-legged external events alone. Interactions contribute `2 * r` consecutive
legs each, so every inversion involving an interaction block is even. This
holds for every time assignment, including ties. -/
theorem legOrderPerm_sign
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (legOrderPerm (r := r) externalTime σ) =
      (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
        if a.val < b.val ∧ externalTime a < externalTime b then 1 else 0) := by
  classical
  let f := fixedEventShuffle (r := r) E n
  let m := eventBlockShuffle (r := r) externalTime σ
  have hrel : f.ambientRelabel m =
      legOrderPerm (r := r) externalTime σ := rfl
  rw [← hrel, Combinatorics.FamilySlotShuffleTo.ambientRelabel_sign_eq_oddBlockInversions
    f m eventRank
    (eventKey externalTime σ)
    (fun a b hab p q => by
      simpa only [f, fixedEventShuffle, hab, false_and, or_false] using
        fixedEventSlotEquiv_lt_iff (r := r) a b p q)
    (eventBlockShuffle_compare (r := r) externalTime σ)]
  congr 1
  simp_rw [Fintype.sum_sum_type]
  simp only [singletonBlockSize, show 1 % 2 = 1 by decide,
    show (2 * r) % 2 = 0 by omega, mul_zero, zero_mul, one_mul, ite_self,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a.val < b.val
  · simp [eventRank, eventKey,
      Prod.Lex.toLex_lt_toLex, hab, not_lt_of_gt hab]
  · simp [eventRank, hab]

/-- The fixed flattened diagram position underlying a mixed-time atomic position. -/
noncomputable def ambientLegPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (r * n + E)) ≃
      Fin (2 * (r * (Finset.univ : Finset (Fin n)).card + E)) :=
  (timeOrderedLegEquiv (r := r) externalTime σ).trans
    (Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n).symm

/-- Unflattening the fixed ambient position underlying a mixed position recovers the canonical leg
identity stored at that mixed position. -/
theorem singletonBlockUnivEquiv_ambientLegPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (r * n + E))) :
    Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n
        (ambientLegPositionEquiv (r := r) externalTime σ p) =
      timeOrderedLegEquiv (r := r) externalTime σ p := by
  exact Equiv.apply_symm_apply _ _

/-- Converting the mixed position of a canonical leg back to fixed order recovers
its flattened diagram position. -/
theorem ambientLegPositionEquiv_legPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (leg : Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :
    ambientLegPositionEquiv (r := r) externalTime σ
        (timeOrderedLegPosition (r := r) externalTime σ leg) =
      (Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n).symm leg := by
  apply (Combinatorics.FiniteIndex.singletonBlockUnivEquiv (r := r) E n).injective
  rw [singletonBlockUnivEquiv_ambientLegPositionEquiv,
    timeOrderedLegEquiv_position, Equiv.apply_symm_apply]

/-- The canonical mixed atomic-leg enumeration is unchanged if every strict comparison
between external and interaction event times is unchanged. The fixed rank also resolves
all equal-time ties identically. -/
theorem timeOrderedLegEquiv_eq_of_comparisons
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ υ : Fin n → ℝ)
    (h : ∀ a b : (Fin (2 * E) ⊕ Fin n),
      (Sum.elim externalTime σ a <
        Sum.elim externalTime σ b) ↔
      (Sum.elim externalTime υ a <
        Sum.elim externalTime υ b)) :
    timeOrderedLegEquiv (r := r) externalTime σ =
      timeOrderedLegEquiv (r := r) externalTime υ := by
  have hrel :
      eventPrecedes externalTime σ =
        eventPrecedes externalTime υ := by
    funext a b
    apply propext
    have heq := eq_iff_eq_of_lt_iff_lt_of_gt_iff_gt (h a b) (h b a)
    simp only [eventPrecedes_iff]
    rw [h b a, heq]
  exact Equiv.ext (congrFun (List.ofFn_injective (by
    simp only [ofFn_timeOrderedLegEquiv, stableEventOrder]
    rw [hrel])))

/-- An interaction-slot permutation on a strict chamber induces an increasing
self-map of the finite atomic positions, hence fixes every position. External
times may coincide with one another or with a vertex (external first). -/
theorem timeOrderedLegEquiv_perm_slots
    {E n : ℕ} (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ)
    (p : Equiv.Perm (Fin n))
    (i : Fin (2 * (r * n + E))) :
    timeOrderedLegEquiv (r := r) externalTime (σ ∘ p.symm) i =
      Sum.map id (Prod.map p id)
        (timeOrderedLegEquiv (r := r) externalTime σ i) := by
  rw [← Equiv.eq_symm_apply]
  symm
  refine (timeOrderedLegPosition_reindex (r := r)
    (t := externalTime) (τ := σ) Function.injective_id p.injective
    externalTime (σ ∘ p.symm) rfl (by funext v; simp) ?_).apply_eq
  rintro (a | a) (b | b) ht hr
  · exact hr
  · exact a.isLt.le.trans (Nat.le_add_right _ _)
  · exact False.elim (not_le_of_gt b.isLt ((Nat.le_add_right _ _).trans hr))
  · have hab : a = b := hσ ht
    subst b
    exact le_rfl

/-! ## Two even bilinear insertions

The two elementary legs of each bilinear share a time. Stable ordering keeps
them adjacent, with their internal order unchanged, even when an interaction
vertex has the same time. The four-field order is obtained by expanding the
two composite events, not by treating a bilinear as an odd field.
-/

/-- The four external times of two bilinears in fixed creation-annihilation order. -/
def pairedExternalTimes (τ τ' : ℝ) : Fin 4 → ℝ :=
  fun e => if e.val < 2 then τ else τ'

/-- Assign each elementary external leg to its time-local bilinear. -/
private def pairedExternalOwner (e : Fin 4) : Fin 2 :=
  if e.val < 2 then 0 else 1

private theorem monotone_pairedExternalOwner : Monotone pairedExternalOwner := by
  exact show ∀ a b : Fin 4, a ≤ b → pairedExternalOwner a ≤ pairedExternalOwner b by decide

private theorem pairedExternalTimes_eq_comp (τ τ' : ℝ) :
    pairedExternalTimes τ τ' = twoPointExternalTimes τ τ' ∘ pairedExternalOwner := by
  funext e
  by_cases h : e.val < 2 <;> simp [pairedExternalTimes, pairedExternalOwner, h]

/-- Expand a composite external event into its two fixed elementary events;
interaction events remain single full vertices. -/
def pairedExternalEventBlock {n : ℕ} :
    (Fin 2 ⊕ Fin n) → List ((Fin 4 ⊕ Fin n))
  | .inl e => if e = 0 then [.inl 0, .inl 1] else [.inl 2, .inl 3]
  | .inr v => [.inr v]

/-- Two bilinear insertions are the two-leg specialization of stable ordering
of contiguous time-local blocks. -/
theorem stableEventOrder_paired {n : ℕ}
    (τ τ' : ℝ) (σ : Fin n → ℝ) :
    stableEventOrder (m := 4) (pairedExternalTimes τ τ') σ =
      (stableEventOrder (m := 2)
        (fun e => if e = 0 then τ else τ') σ).flatMap pairedExternalEventBlock := by
  classical
  let times := twoPointExternalTimes τ τ'
  let owner := Sum.map pairedExternalOwner (id : Fin n → Fin n)
  refine stableEventOrder_eq_flatMap_of_monotone
    (ι := (Fin 2 ⊕ Fin n)) (m := 4)
    (pairedExternalTimes τ τ') σ (Sum.elim times σ)
    eventRank
    (fun _ _ h => finSumFinEquiv.injective (Fin.ext h))
    (stableEventOrder (m := 2) times σ)
    (stableEventOrder_nodup (m := 2) times σ)
    (stableEventOrder_all_mem (m := 2) times σ)
    ?_ owner pairedExternalEventBlock ?_ ?_ ?_ ?_
  · exact (stableEventOrder_pairwise (m := 2) times σ).imp
      fun {a b} h => (eventPrecedes_iff (m := 2) times σ a b).1 h
  · rintro (a | a) (x | x)
    · fin_cases a <;> fin_cases x <;> simp [pairedExternalEventBlock, owner, pairedExternalOwner]
    · fin_cases a <;> simp [pairedExternalEventBlock, owner]
    · simp [pairedExternalEventBlock, owner]
    · simp [pairedExternalEventBlock, owner, eq_comm]
  · rintro (e | v)
    · exact congrFun (pairedExternalTimes_eq_comp τ τ') e
    · rfl
  · rintro (x | x) (y | y) h
    · exact monotone_pairedExternalOwner h
    · exact (pairedExternalOwner x).isLt.le.trans (Nat.le_add_right _ y.val)
    · exact False.elim (not_le_of_gt y.isLt (Nat.le_trans (Nat.le_add_right _ x.val) h))
    · simpa [eventRank, owner] using
        Nat.add_le_add_left (Nat.le_of_add_le_add_left h) 2
  · rintro (a | v)
    · fin_cases a <;> norm_num [pairedExternalEventBlock, eventRank,
        List.pairwise_cons]
      all_goals exact Nat.lt_succ_self _
    · simp [pairedExternalEventBlock]

/-- Time-local composite sources of even fermionic parity have no overall
exchange sign. A monotone owner map describes consecutive external blocks;
the times are constant on each block. Interactions already have even arity.
This includes empty blocks and arbitrary equal-time ties. -/
theorem legOrderPerm_sign_of_even_blocks
    {ι : Type*} [LinearOrder ι] [Finite ι] {E n : ℕ}
    (owner : Fin (2 * E) → ι) (hmono : Monotone owner)
    (hcard : ∀ v, 2 ∣ Fintype.card {a // owner a = v})
    (time : ι → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (legOrderPerm (r := r)
      (E := E) (time ∘ owner) σ) = 1 := by
  classical
  have hcmp (a b : Fin (2 * E)) :
      (a.val < b.val ∧ time (owner a) < time (owner b)) ↔
        (owner a < owner b ∧ time (owner a) < time (owner b)) :=
    and_congr_left fun ht =>
      ⟨fun hab => lt_of_le_of_ne (hmono (show a ≤ b from le_of_lt hab))
        (fun h => (ne_of_lt ht) (congrArg time h)), hmono.reflect_lt⟩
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
  rw [legOrderPerm_sign]
  change (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
    if a.val < b.val ∧ time (owner a) < time (owner b) then 1 else 0) = _
  rw [Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) _, Nat.mod_eq_zero_of_dvd hdiv, pow_zero]

/-- Bilinear insertions are the two-block specialization of even-source parity. -/
theorem legOrderPerm_sign_paired
    {n : ℕ} (τ τ' : ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (legOrderPerm (r := r)
      (E := 2) (pairedExternalTimes τ τ') σ) = 1 := by
  rw [pairedExternalTimes_eq_comp]
  exact legOrderPerm_sign_of_even_blocks (r := r)
    (E := 2) pairedExternalOwner monotone_pairedExternalOwner
    (by intro v; fin_cases v <;> decide) (twoPointExternalTimes τ τ') σ

/-- At two external insertions, the full atomic permutation reverses sign
exactly when the two external fields are exchanged. Interaction times,
including all equal-time ties, impose no further sign. -/
theorem legOrderPerm_sign_twoPoint
    {n : ℕ} (τ τ' : ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign
        (legOrderPerm (r := r)
          (E := 1) (twoPointExternalTimes τ τ') σ) =
      (if τ < τ' then (-1 : ℤˣ) else 1) := by
  classical
  rw [legOrderPerm_sign]
  change (-1 : ℤˣ) ^ (∑ a : Fin 2, ∑ b : Fin 2,
    if a.val < b.val ∧ twoPointExternalTimes τ τ' a < twoPointExternalTimes τ τ' b
    then 1 else 0) = _
  simp only [Fin.sum_univ_two]
  by_cases h : τ < τ' <;> simp [h]


/-! ## Time-labelled fields on mixed atomic legs -/

variable {Mode : Type*}

/-- Time-labelled field carried by one canonical external-insertion leg. -/
def timedLegField {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * E) ⊕ (Fin n × Fin (2 * k)) → TimedField Mode
  | .inl e => ⟨externalTime e, externalLabel e⟩
  | .inr leg => ⟨σ leg.1, Common.NumberConservingVertexLabel.localLeg (q leg.1) (Fin.cast (two_mul k) leg.2)⟩

/-- Mixed-time atomic field family obtained by reading the canonical leg represented at each mixed
position. -/
noncomputable def timeOrderedFields {E n k : ℕ}
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    Fin (2 * (k * n + E)) → TimedField Mode :=
  fun p => timedLegField externalLabel externalTime q σ
    (timeOrderedLegEquiv (r := k) externalTime σ p)

/-- Relabeling external and interaction slots preserves the concrete time-labelled field
on each canonical atomic leg. The maps need not be order preserving: this identity
concerns the identity of the field, not a permutation sign. -/
theorem timedLegField_map
    {E₁ E₂ m n k : ℕ}
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (leg : Fin (2 * E₁) ⊕ (Fin m × Fin (2 * k))) :
    timedLegField
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) leg =
      timedLegField externalLabel externalTime q σ
        (Sum.map fExternal (Prod.map fInteraction id) leg) := by
  rcases leg with e | ⟨v, l⟩ <;> rfl

/-- Relabeling the interaction slots together with their times and labels leaves
the mixed-time field family unchanged when the interaction times are injective.
The external-first tie convention still allows equal external and interaction times. -/
theorem timeOrderedFields_perm_slots
    {E n k : ℕ} (externalLabel : Fin (2 * E) → FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) (p : Equiv.Perm (Fin n)) :
    timeOrderedFields externalLabel externalTime
        (q ∘ p.symm) (σ ∘ p.symm) =
      timeOrderedFields externalLabel externalTime q σ := by
  funext i
  simp only [timeOrderedFields]
  rw [timeOrderedLegEquiv_perm_slots (r := k) externalTime σ hσ p i]
  simpa [Function.comp_def] using
    (timedLegField_map id p externalLabel externalTime
      (q ∘ p.symm) (σ ∘ p.symm)
      (timeOrderedLegEquiv (r := k) externalTime σ i)).symm

end SecondQuantization.Common
