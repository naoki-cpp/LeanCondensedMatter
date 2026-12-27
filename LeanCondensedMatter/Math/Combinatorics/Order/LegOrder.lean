import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Stable leg order and permutation parity

Each left event contributes one leg and each right event contributes `2 * r` consecutive
legs. Timestamps belong to any linearly ordered type. The same block shuffle determines
positions and signs, with the original left-first order at ties.
-/

namespace Combinatorics

variable {α : Type*} [LinearOrder α]
variable {E₁ E₂ m n r : ℕ}

open FiniteIndex (singletonBlockSize singletonBlockSigmaEquiv)

private theorem eventBlockSize_sum (E n : ℕ) :
    (∑ e : Fin (2 * E) ⊕ Fin n, singletonBlockSize (2 * r) e) = 2 * (r * n + E) := by
  rw [Fintype.sum_sum_type]
  simp [singletonBlockSize]
  ring

/-- Enumerate the dependent sum in the supplied event order. Keep the sorting
implementation opaque to downstream proofs. -/
private noncomputable opaque eventBlockSlots {E n : ℕ}
    (order : Fin (2 * E + n) ≃ Fin (2 * E) ⊕ Fin n) :
    Fin (2 * (r * n + E)) ≃o Lex (Σ i : Fin (2 * E + n),
      Fin (singletonBlockSize (2 * r) (order i))) :=
  FiniteIndex.dependentBlockOrderIso _
    ((Equiv.sum_comp order _).trans (eventBlockSize_sum (r := r) E n))

private noncomputable def eventBlockShuffle {E n : ℕ}
    (order : Fin (2 * E + n) ≃ Fin (2 * E) ⊕ Fin n) :
    FamilySlotShuffleTo (singletonBlockSize (A := Fin (2 * E)) (B := Fin n) (2 * r))
      (2 * (r * n + E)) :=
  FamilySlotShuffleTo.ofBlockOrder (singletonBlockSize (2 * r))
    order (eventBlockSlots (r := r) order)

/-- Exact bijection from mixed-time atomic positions to canonical legs. The
ordered-block shuffle determines the positions used both here and in parity
computations; no second order is chosen from the atomic leg list. -/
noncomputable def timeOrderedLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Fin (2 * (r * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin (2 * r)) :=
  (eventBlockShuffle (r := r) (stableEventEquiv externalTime σ)).slotEquiv.symm.trans
    (singletonBlockSigmaEquiv (2 * r))

/-- Atomic legs in the same local coordinates as the event shuffle. -/
def eventLegs {E n : ℕ} (e : (Fin (2 * E) ⊕ Fin n)) :
    List (Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :=
  List.ofFn fun l => singletonBlockSigmaEquiv (2 * r) ⟨e, l⟩

/-- Expanding a single event commutes with relabeling its slots, independently of times or ties. -/
private theorem map_eventLegs
    (f : Fin (2 * E₁) → Fin (2 * E₂)) (g : Fin m → Fin n)
    (e : Fin (2 * E₁) ⊕ Fin m) :
    (eventLegs (r := r) e).map (Sum.map f (Prod.map g id)) = eventLegs (r := r) (Sum.map f g e) := by
  cases e <;> rw [eventLegs, List.map_ofFn] <;> rfl

/-- Enumerating the mixed-position equivalence expands each event in stable order,
without choosing a second order on atomic legs. -/
theorem ofFn_timeOrderedLegEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    List.ofFn (timeOrderedLegEquiv (r := r) externalTime σ) =
      (stableEventOrder externalTime σ).flatMap (eventLegs (r := r)) := by
  let order := stableEventEquiv externalTime σ
  let iso := eventBlockSlots (r := r) order
  let block := singletonBlockSigmaEquiv (A := Fin (2 * E)) (B := Fin n) (2 * r)
  change List.ofFn (fun p => block ⟨order (ofLex (iso.toEquiv p)).1,
    (ofLex (iso.toEquiv p)).2⟩) = _
  rw [FiniteIndex.ofFn_dependentBlockOrderIso iso (fun i l => block ⟨order i, l⟩),
    ← ofFn_stableEventEquiv, List.flatMap_def, List.map_ofFn]
  rfl

/-- The mixed position of a canonical half-edge, whether from a source or an interaction. -/
noncomputable def timeOrderedLegPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (leg : Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) : Fin (2 * (r * n + E)) :=
  (timeOrderedLegEquiv (r := r) externalTime σ).symm leg

/-- Reading off the mixed positions along the atomic list gives a strictly
increasing sequence. This order restricts to every sublist. -/
private theorem pairwise_legPosition
    {E n : ℕ} (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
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
    {t : Fin (2 * E₁) → α} {τ : Fin m → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (externalTime : Fin (2 * E₂) → α) (σ : Fin n → α)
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
    (externalTime : Fin (2 * E₂) → α) (σ : Fin n → α) :
    StrictMono (fun p : Fin (2 * (r * m + E₁)) =>
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map fExternal (Prod.map fInteraction id)
          (timeOrderedLegEquiv (r := r)
            (externalTime ∘ fExternal) (σ ∘ fInteraction) p))) := by
  exact timeOrderedLegPosition_reindex (r := r)
    hExternal.injective hInteraction.injective externalTime σ rfl rfl
    (fun a b _ => (finSumFinEquiv_map_val_le_iff hExternal hInteraction a b).2)

/-- On an ordered vacuum-only time chamber, the canonical even-width leg order
agrees with mixed-time atomic positions. -/
theorem timeOrderedLegPosition_zero_strictMono_of_strictAnti
    {n : ℕ} (σ : Fin n → α) (hσ : StrictAnti σ) :
    StrictMono (fun q : Fin (2 * (r * n)) =>
      timeOrderedLegPosition (r := r) (E := 0)
        (Fin.elim0 : Fin 0 → α) σ
        (Sum.inr
          ((FiniteIndex.evenBlockEquiv r n q).1,
            (FiniteIndex.evenBlockEquiv r n q).2))) := by
  have h := pairwise_legPosition (r := r)
    (E := 0) (Fin.elim0 : Fin 0 → α) σ
  rw [stableEventOrder_of_antitone _ σ hσ.antitone,
    List.ofFn_zero, List.foldr_nil, List.flatMap_def, List.map_ofFn] at h
  let g : Fin n → Fin (2 * r) → Fin 0 ⊕ (Fin n × Fin (2 * r)) := fun i j => Sum.inr (i, j)
  change (List.ofFn fun i => List.ofFn (g i)).flatten.Pairwise _ at h
  rw [← FiniteIndex.ofFn_blockEquiv (show 2 * (r * n) = n * (2 * r) by ac_rfl) g,
    List.pairwise_ofFn] at h
  exact h

/-- Permutation from the fixed flattened diagram-leg order to mixed-time atomic positions. -/
noncomputable def legOrderPerm {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Equiv.Perm (Fin (2 * (r * n + E))) :=
  (finCongr (by simp)).trans
    ((FiniteIndex.singletonBlockUnivEquiv (r := r) E n).trans
      (timeOrderedLegEquiv (r := r) externalTime σ).symm)

/-! ## Event-block permutation parity for singleton external and even interaction events -/

private noncomputable def fixedEventSlotEquiv (E n : ℕ) :
    (Σ e : (Fin (2 * E) ⊕ Fin n), Fin (singletonBlockSize (2 * r) e)) ≃
      Fin (2 * (r * n + E)) :=
  (singletonBlockSigmaEquiv (2 * r)).trans
    ((finCongr (by simp)).trans
      (FiniteIndex.singletonBlockUnivEquiv (r := r) E n)).symm

/-- The canonical left-first block order agrees with the diagram coordinates.
It suffices to check that the change of finite ordinal coordinates is increasing. -/
private theorem fixedEventSlotEquiv_eq (E n : ℕ) :
    (eventBlockShuffle (r := r) (E := E) (n := n) finSumFinEquiv.symm).slotEquiv =
      fixedEventSlotEquiv (r := r) E n := by
  let f := eventBlockShuffle (r := r) (E := E) (n := n) finSumFinEquiv.symm
  let g := fixedEventSlotEquiv (r := r) E n
  let S := (Finset.univ : Finset (Fin n))
  have hm : StrictMono (fun i => g (f.slotEquiv.symm i)) := by
    intro i j hij
    obtain ⟨⟨a, p⟩, rfl⟩ := f.slotEquiv.surjective i
    obtain ⟨⟨b, q⟩, rfl⟩ := f.slotEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    by_cases hab : a = b
    · subst b
      have hpq := (f.strictMono a).lt_iff_lt.mp hij
      cases a with
      | inl _ => exact (not_lt_of_ge (le_of_eq (Subsingleton.elim (α := Fin 1) q p)) hpq).elim
      | inr v =>
        let w : ↥S := ⟨v, Finset.mem_univ _⟩
        exact (FiniteIndex.blockIndex_lt_iff (r := r) (E := E) w w p q).mpr (.inr ⟨rfl, hpq⟩)
    have h : eventRank a < eventRank b :=
      (FamilySlotShuffleTo.ofBlockOrder_lt_iff (singletonBlockSize (2 * r))
        finSumFinEquiv.symm (eventBlockSlots (r := r) (E := E) (n := n) finSumFinEquiv.symm)
        a b hab p q).mp hij
    rcases a with a | a <;> rcases b with b | b
    · change (FiniteIndex.singletonIndex (r := r) E S a).val <
        (FiniteIndex.singletonIndex (r := r) E S b).val
      rw [FiniteIndex.singletonIndex_val, FiniteIndex.singletonIndex_val]
      exact h
    · exact FiniteIndex.singletonIndex_lt_blockIndex (r := r) a (⟨b, Finset.mem_univ _⟩ : ↥S) q
    · exact (not_lt_of_ge (b.isLt.le.trans (Nat.le_add_right _ a.val)) h).elim
    · change 2 * E + a.val < 2 * E + b.val at h
      rw [Nat.add_lt_add_iff_left] at h
      exact (FiniteIndex.blockIndex_lt_iff (r := r) (E := E)
        (⟨a, Finset.mem_univ _⟩ : ↥S) ⟨b, Finset.mem_univ _⟩ p q).mpr
          (.inl h)
  apply Equiv.ext
  intro x
  have h : g (f.slotEquiv.symm (f.slotEquiv x)) = f.slotEquiv x := hm.apply_eq
  simpa only [Equiv.symm_apply_apply] using h.symm

private theorem eventBlockShuffle_compare
    {E n : ℕ} (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (a b : Fin (2 * E) ⊕ Fin n) (hab : a ≠ b)
    (p : Fin (singletonBlockSize (2 * r) a)) (q : Fin (singletonBlockSize (2 * r) b)) :
    (eventBlockShuffle (r := r) (stableEventEquiv externalTime σ)).slotEquiv ⟨a, p⟩ <
      (eventBlockShuffle (r := r) (stableEventEquiv externalTime σ)).slotEquiv ⟨b, q⟩ ↔
      eventKey externalTime σ a <
        eventKey externalTime σ b := by
  let order := stableEventEquiv externalTime σ
  have hs := stableEventOrder_pairwise externalTime σ
  rw [← ofFn_stableEventEquiv, List.pairwise_ofFn] at hs
  have hmono : StrictMono (eventKey externalTime σ ∘ order) := by
    intro i j hij
    exact lt_of_le_of_ne (hs hij) ((eventKey_injective externalTime σ).ne
      (order.injective.ne (ne_of_lt hij)))
  refine (FamilySlotShuffleTo.ofBlockOrder_lt_iff (singletonBlockSize (2 * r))
    order (eventBlockSlots (r := r) order) a b hab p q).trans ?_
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    (hmono.lt_iff_lt (a := order.symm a) (b := order.symm b)).symm

/-- Relative mixed positions of distinct events do not depend on their
local atomic leg indices. -/
theorem timeOrderedLegPosition_interaction_lt_iff
    {E n : ℕ} (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (v : Fin n) (a : Fin (2 * E) ⊕ (Fin n × Fin (2 * r)))
    (hne : ∀ l : Fin (2 * r), a ≠ Sum.inr (v, l))
    (k l : Fin (2 * r)) :
    (timeOrderedLegPosition (r := r) externalTime σ
      (Sum.inr (v, k)) <
        timeOrderedLegPosition (r := r) externalTime σ a) ↔
    (timeOrderedLegPosition (r := r) externalTime σ
      (Sum.inr (v, l)) <
        timeOrderedLegPosition (r := r) externalTime σ a) := by
  obtain ⟨⟨event, p⟩, rfl⟩ := (singletonBlockSigmaEquiv (2 * r)).surjective a
  have hne' : (Sum.inr v : (Fin (2 * E) ⊕ Fin n)) ≠ event := by
    intro h
    subst event
    exact hne p rfl
  have h₁ := eventBlockShuffle_compare (r := r) externalTime σ
    (Sum.inr v) event hne' k p
  have h₂ := eventBlockShuffle_compare (r := r) externalTime σ
    (Sum.inr v) event hne' l p
  let pos := timeOrderedLegPosition (r := r) externalTime σ
  let block := singletonBlockSigmaEquiv (A := Fin (2 * E)) (B := Fin n) (2 * r)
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
    {E n : ℕ} (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Equiv.Perm.sign (legOrderPerm (r := r) externalTime σ) =
      (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
        if a.val < b.val ∧ externalTime a < externalTime b then 1 else 0) := by
  classical
  let f := eventBlockShuffle (r := r) (E := E) (n := n) finSumFinEquiv.symm
  let m := eventBlockShuffle (r := r) (stableEventEquiv externalTime σ)
  have hrel : f.ambientRelabel m =
      legOrderPerm (r := r) externalTime σ := by
    unfold FamilySlotShuffleTo.ambientRelabel f
    rw [fixedEventSlotEquiv_eq]
    rfl
  rw [← hrel, FamilySlotShuffleTo.ambientRelabel_sign_eq_oddBlockInversions
    f m eventRank
    (eventKey externalTime σ)
    (FamilySlotShuffleTo.ofBlockOrder_lt_iff (singletonBlockSize (2 * r))
      finSumFinEquiv.symm (eventBlockSlots (r := r) (E := E) (n := n) finSumFinEquiv.symm))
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
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Fin (2 * (r * n + E)) ≃
      Fin (2 * (r * (Finset.univ : Finset (Fin n)).card + E)) :=
  (timeOrderedLegEquiv (r := r) externalTime σ).trans
    (FiniteIndex.singletonBlockUnivEquiv (r := r) E n).symm

/-- Unflattening the fixed ambient position underlying a mixed position recovers the canonical leg
identity stored at that mixed position. -/
theorem singletonBlockUnivEquiv_ambientLegPositionEquiv {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (p : Fin (2 * (r * n + E))) :
    FiniteIndex.singletonBlockUnivEquiv (r := r) E n
        (ambientLegPositionEquiv (r := r) externalTime σ p) =
      timeOrderedLegEquiv (r := r) externalTime σ p := by
  exact Equiv.apply_symm_apply _ _

/-- Converting the mixed position of a canonical leg back to fixed order recovers
its flattened diagram position. -/
theorem ambientLegPositionEquiv_legPosition {E n : ℕ}
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (leg : Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :
    ambientLegPositionEquiv (r := r) externalTime σ
        (timeOrderedLegPosition (r := r) externalTime σ leg) =
      (FiniteIndex.singletonBlockUnivEquiv (r := r) E n).symm leg := by
  apply (FiniteIndex.singletonBlockUnivEquiv (r := r) E n).injective
  simp only [singletonBlockUnivEquiv_ambientLegPositionEquiv, timeOrderedLegPosition,
    Equiv.apply_symm_apply]

/-- Relabeling the fixed slots of a mixed position acts only on its interaction
vertex. External legs and local indices are unchanged, including at time ties. -/
theorem singletonBlockCongr_ambientLegPositionEquiv {E n N : ℕ} {T : Finset (Fin N)}
    (e : ↥(Finset.univ : Finset (Fin n)) ≃ ↥T)
    (t : Fin (2 * E) → α) (σ : Fin n → α) (p : Fin (2 * (r * n + E))) :
    FiniteIndex.singletonBlockCongr (r := r) (E := E) e
        (ambientLegPositionEquiv (r := r) t σ p) =
      (FiniteIndex.singletonBlockEquiv (r := r) E T).symm
        (Sum.map id (Prod.map (fun v => e ⟨v, Finset.mem_univ v⟩) id)
          (timeOrderedLegEquiv (r := r) t σ p)) := by
  simp only [ambientLegPositionEquiv, FiniteIndex.singletonBlockCongr,
    FiniteIndex.singletonBlockUnivEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply]
  rcases timeOrderedLegEquiv (r := r) t σ p with a | ⟨v, l⟩ <;> rfl

/-- The inverse leg permutation uses the increasing enumeration of any support. -/
theorem legOrderPerm_symm_apply {E N : ℕ} (T : Finset (Fin N))
    (t : Fin (2 * E) → α) (σ : Fin T.card → α) (p : Fin (2 * (r * T.card + E))) :
    (legOrderPerm (r := r) t σ).symm p =
      (FiniteIndex.singletonBlockEquiv (r := r) E T).symm
        (Sum.map id (Prod.map (T.orderIsoOfFin rfl) id) (timeOrderedLegEquiv (r := r) t σ p)) := by
  have h := singletonBlockCongr_ambientLegPositionEquiv (r := r) (standardSlotEquiv T rfl).symm t σ p
  change (FiniteIndex.singletonBlockCongr (r := r) (E := E) (standardSlotEquiv T rfl)).symm
    (ambientLegPositionEquiv (r := r) t σ p) = _ at h
  rw [FiniteIndex.singletonBlockCongr_standardize] at h
  exact h

/-- The canonical mixed atomic-leg enumeration is unchanged if every strict comparison
between external and interaction event times is unchanged. The fixed rank also resolves
all equal-time ties identically. -/
theorem timeOrderedLegEquiv_eq_of_comparisons
    {E n : ℕ} (externalTime : Fin (2 * E) → α)
    (σ υ : Fin n → α)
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
    {E n : ℕ} (externalTime : Fin (2 * E) → α)
    (σ : Fin n → α) (hσ : Function.Injective σ)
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

/-- Consecutive even source blocks with constant timestamps have positive permutation sign,
including empty blocks and arbitrary ties. -/
theorem legOrderPerm_sign_of_even_blocks
    {ι : Type*} [LinearOrder ι] [Finite ι] {E n : ℕ}
    (owner : Fin (2 * E) → ι) (hmono : Monotone owner)
    (hcard : ∀ v, 2 ∣ Fintype.card {a // owner a = v})
    (time : ι → α) (σ : Fin n → α) :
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
    refine Fintype.dvd_sum_equiv_sigma_of_dvd_card (Equiv.sigmaFiberEquiv owner)
      (fun b => if owner a < owner b ∧ time (owner a) < time (owner b) then 1 else 0)
      ?_ hcard
    exact fun _ b c => congrArg (fun v => if owner a < v ∧ time (owner a) < time v then 1 else 0)
      (b.property.trans c.property.symm)
  rw [legOrderPerm_sign]
  change (-1 : ℤˣ) ^ (∑ a : Fin (2 * E), ∑ b : Fin (2 * E),
    if a.val < b.val ∧ time (owner a) < time (owner b) then 1 else 0) = _
  rw [Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) _, Nat.mod_eq_zero_of_dvd hdiv, pow_zero]

end Combinatorics
