import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.ModEq
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Inter-block inversion counts of finite-family shuffles

Block inversion counts record how distinct blocks interleave. An explicit block order selects
one orientation per pair of blocks for the total count. Modular agreement transports from each
block pair to that total. These counts are independent of permutation signs and pairing crossings.
-/

open scoped BigOperators

namespace Combinatorics

variable {ι : Type*}

/-- Number of ambient-order inversions in which a slot of a distinct block `j` occurs
before a slot of block `i`. The diagonal is zero, so this records only inter-block inversions.
The orientation is explicit so consumers can choose the block order supplied by their own semantics
rather than imposing an order on the family index type here. -/
noncomputable def FamilySlotShuffleTo.blockInversionCount {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) (i j : ι) : ℕ := by
  classical
  exact if i = j then 0
    else
      ∑ p : Fin (size i), ∑ q : Fin (size j),
        if shuffle.slotEquiv ⟨j, q⟩ < shuffle.slotEquiv ⟨i, p⟩ then 1 else 0

@[simp]
theorem FamilySlotShuffleTo.blockInversionCount_self {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) (i : ι) :
    shuffle.blockInversionCount i i = 0 := by
  classical
  simp [FamilySlotShuffleTo.blockInversionCount]

theorem FamilySlotShuffleTo.blockInversionCount_of_ne {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) {i j : ι} (hij : i ≠ j) :
    shuffle.blockInversionCount i j =
      ∑ p : Fin (size i), ∑ q : Fin (size j),
        if shuffle.slotEquiv ⟨j, q⟩ < shuffle.slotEquiv ⟨i, p⟩ then 1 else 0 := by
  classical
  simp [FamilySlotShuffleTo.blockInversionCount, hij]

/-- An empty block contributes no inter-block inversions in either argument. -/
theorem FamilySlotShuffleTo.blockInversionCount_eq_zero_of_size_zero
    {size : ι → ℕ} {total : ℕ} (shuffle : FamilySlotShuffleTo size total)
    (i j : ι) (h : size i = 0 ∨ size j = 0) :
    shuffle.blockInversionCount i j = 0 := by
  classical
  rcases h with hi | hj
  · simp [FamilySlotShuffleTo.blockInversionCount, hi]
  · simp [FamilySlotShuffleTo.blockInversionCount, hj]

/-- An inter-block inversion count depends only on the two sets of ambient
positions occupied by the blocks, not their local enumerations. -/
theorem FamilySlotShuffleTo.blockInversionCount_eq_sum_blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    {i j : ι} (hij : i ≠ j) :
    shuffle.blockInversionCount i j =
      ∑ x ∈ shuffle.blockSlotSet i,
        ∑ y ∈ shuffle.blockSlotSet j, if y < x then 1 else 0 := by
  rw [shuffle.blockInversionCount_of_ne hij]
  simp only [FamilySlotShuffleTo.blockSlotSet, Finset.sum_map, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.sigmaMk_apply]

/-- For distinct blocks, only the occupied sets of the two blocks affect the inversion count.
Matching positions force equal cardinalities without identifying the index types. -/
theorem FamilySlotShuffleTo.blockInversionCount_eq_of_blockSlotSet
    {κ : Type*} {size₁ : ι → ℕ} {size₂ : κ → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size₁ total)
    (τ : FamilySlotShuffleTo size₂ total)
    {i j : ι} {k l : κ} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : σ.blockSlotSet i = τ.blockSlotSet k) (hj : σ.blockSlotSet j = τ.blockSlotSet l) :
    σ.blockInversionCount i j = τ.blockInversionCount k l := by
  rw [σ.blockInversionCount_eq_sum_blockSlotSet hij,
    τ.blockInversionCount_eq_sum_blockSlotSet hkl, hi, hj]

/-- Total inter-block inversion count relative to an explicit ordering of the blocks.

The order selects exactly one orientation of every unordered pair of distinct blocks. Keeping that
choice explicit avoids imposing an arbitrary order on the family index type. -/
noncomputable def FamilySlotShuffleTo.orderedBlockInversionCount [Fintype ι]
    {size : ι → ℕ} {total : ℕ} (shuffle : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) : ℕ :=
  ∑ ij ∈ (Finset.univ : Finset ι).offDiag,
    if blockOrder ij.1 < blockOrder ij.2
    then shuffle.blockInversionCount ij.1 ij.2 else 0

/-- Blocks with zero size can be omitted from the ordered inversion sum. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_eq_sum_offDiag
    [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (order : ι ≃ Fin (Fintype.card ι)) (support : Finset ι)
    (hzero : ∀ i ∉ support, size i = 0) :
    shuffle.orderedBlockInversionCount order =
      ∑ ij ∈ support.offDiag,
        if order ij.1 < order ij.2 then shuffle.blockInversionCount ij.1 ij.2 else 0 := by
  classical
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  symm
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hij).2.2⟩
  · intro ij hij hn
    have hz : size ij.1 = 0 ∨ size ij.2 = 0 := by
      by_cases hi : ij.1 ∈ support
      · exact Or.inr (hzero _ (fun hj => hn (Finset.mem_offDiag.mpr
          ⟨hi, hj, (Finset.mem_offDiag.mp hij).2.2⟩)))
      · exact Or.inl (hzero _ hi)
    simp [shuffle.blockInversionCount_eq_zero_of_size_zero _ _ hz]

/-- Concatenating blocks in the reference order creates no inter-block inversions. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_ofBlockOrder
    [Fintype ι] {total : ℕ} (size : ι → ℕ) (order : ι ≃ Fin (Fintype.card ι))
    (slots : Fin total ≃o Lex (Σ i, Fin (size (order.symm i)))) :
    (FamilySlotShuffleTo.ofBlockOrder size order.symm slots).orderedBlockInversionCount order =
      0 := by
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hne := (Finset.mem_offDiag.mp hij).2.2
  split_ifs with hlt
  · rw [FamilySlotShuffleTo.blockInversionCount_of_ne _ hne]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    exact ite_eq_right fun h => (asymm hlt)
      ((FamilySlotShuffleTo.ofBlockOrder_lt_iff size order.symm slots _ _ hne.symm q p).mp h)
  · rfl

/-- A family with at most one block has no inter-block inversions. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_eq_zero_of_subsingleton
    [Fintype ι] [Subsingleton ι] {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (order : ι ≃ Fin (Fintype.card ι)) :
    shuffle.orderedBlockInversionCount order = 0 := by
  classical
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  exact Finset.sum_eq_zero fun ij hij =>
    ((Finset.mem_offDiag.mp hij).2.2 (Subsingleton.elim ij.1 ij.2)).elim

/-- Ambient-size casts also preserve the total ordered inter-block
inversion count, for every explicit order of the blocks. -/
theorem FamilySlotShuffleTo.castTotalEquiv_orderedBlockInversionCount
    [Fintype ι] {size : ι → ℕ} {m n : ℕ}
    (shuffle : FamilySlotShuffleTo size m) (h : m = n)
    (order : ι ≃ Fin (Fintype.card ι)) :
    ((FamilySlotShuffleTo.castTotalEquiv h) shuffle).orderedBlockInversionCount order =
      shuffle.orderedBlockInversionCount order := by
  cases h
  rfl

/-- Pointwise modular agreement of inter-block inversion counts transports to the total ordered
inter-block inversion count for the same block order. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_modEq
    [Fintype ι] {size₁ size₂ : ι → ℕ} {total₁ total₂ n : ℕ}
    (σ : FamilySlotShuffleTo size₁ total₁)
    (τ : FamilySlotShuffleTo size₂ total₂)
    (blockOrder : ι ≃ Fin (Fintype.card ι))
    (h : ∀ i j, i ≠ j →
      Nat.ModEq n (σ.blockInversionCount i j) (τ.blockInversionCount i j)) :
    Nat.ModEq n
      (σ.orderedBlockInversionCount blockOrder)
      (τ.orderedBlockInversionCount blockOrder) := by
  classical
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  refine Nat.ModEq.sum (n := n) ?_
  intro ij hij
  simp only [Finset.mem_offDiag] at hij
  by_cases hlt : blockOrder ij.1 < blockOrder ij.2
  · simp only [hlt, ite_eq_left]
    exact h ij.1 ij.2 hij.2.2
  · simp only [hlt, ite_false]
    exact Nat.ModEq.refl 0

/-- A selected prefix determines the inversion count modulo a common divisor of the
remaining fiber sizes, provided each remaining fiber compares uniformly with each
slot of another block. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_dvd_card
    [Fintype ι] {size ext : ι → ℕ} {total totalExt : ℕ}
    {V : ι → Type*} {L : ∀ i, V i → Type*}
    [∀ i, Finite (V i)] [∀ i v, Fintype (L i v)]
    {n : ℕ}
    (σ : FamilySlotShuffleTo size total) (τ : FamilySlotShuffleTo ext totalExt)
    (order : ι ≃ Fin (Fintype.card ι))
    (e : ∀ i, (Fin (ext i) ⊕ (Σ v : V i, L i v)) ≃ Fin (size i))
    (hcard : ∀ i v, n ∣ Fintype.card (L i v))
    (hext : ∀ i j, i ≠ j → ∀ p q,
      (σ.slotEquiv ⟨j, e j (.inl q)⟩ < σ.slotEquiv ⟨i, e i (.inl p)⟩) ↔
        τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩)
    (hprefix : ∀ i j (p : Fin (ext i)) (v : V j) (q : L j v),
      σ.slotEquiv ⟨i, e i (.inl p)⟩ < σ.slotEquiv ⟨j, e j (.inr ⟨v, q⟩)⟩)
    (hint : ∀ i j, i ≠ j → ∀ (v : V i) (w : V j) (p r : L i v) (q : L j w),
      (σ.slotEquiv ⟨j, e j (.inr ⟨w, q⟩)⟩ < σ.slotEquiv ⟨i, e i (.inr ⟨v, p⟩)⟩) ↔
      (σ.slotEquiv ⟨j, e j (.inr ⟨w, q⟩)⟩ < σ.slotEquiv ⟨i, e i (.inr ⟨v, r⟩)⟩)) :
    Nat.ModEq n (σ.orderedBlockInversionCount order) (τ.orderedBlockInversionCount order) := by
  classical
  let : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite (V i)
  apply σ.orderedBlockInversionCount_modEq τ order
  intro i j hij
  rw [σ.blockInversionCount_of_ne hij, τ.blockInversionCount_of_ne hij]
  let f (p : Fin (ext i) ⊕ (Σ v : V i, L i v))
      (q : Fin (ext j) ⊕ (Σ w : V j, L j w)) : ℕ :=
    if σ.slotEquiv ⟨j, e j q⟩ < σ.slotEquiv ⟨i, e i p⟩ then 1 else 0
  have hsum :
      (∑ p : Fin (size i), ∑ q : Fin (size j),
        if σ.slotEquiv ⟨j, q⟩ < σ.slotEquiv ⟨i, p⟩ then (1 : ℕ) else 0) =
        ∑ p, ∑ q, f p q := by
    rw [← Equiv.sum_comp (e i)]
    apply Finset.sum_congr rfl
    intro p _
    exact (Equiv.sum_comp (e j) _).symm
  rw [hsum, Fintype.sum_sum_type]
  have hselected :
      (∑ p : Fin (ext i), ∑ q, f (.inl p) q) =
        ∑ p : Fin (ext i), ∑ q : Fin (ext j),
          if τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩ then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_sum_type]
    have hz : (∑ q : Σ w : V j, L j w, f (.inl p) (.inr q)) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨w, q⟩ _
      exact ite_eq_right (not_lt_of_ge (le_of_lt (hprefix i j p w q)))
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun q _ => if_congr (hext i j hij p q) rfl rfl
  have hremaining : n ∣ ∑ p : Σ v : V i, L i v, ∑ q, f (.inr p) q := by
    refine Fintype.dvd_sum_equiv_sigma_of_dvd_card (Equiv.refl _) _ ?_ (hcard i)
    rintro ⟨v, p⟩ ⟨w, r⟩ h
    change v = w at h
    subst w
    apply Finset.sum_congr rfl
    intro q _
    rcases q with q | ⟨w, q⟩
    · simp only [f, hprefix j i q v p, hprefix j i q v r, ite_true]
    · exact if_congr (hint i j hij v w p r q) rfl rfl
  rw [hselected]
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hremaining, add_zero, Nat.mod_mod]

/-- Transport the total ordered inter-block inversion count along a block equivalence
preserving pairwise inversion counts and the chosen block order. The ambient slot
counts may differ. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_congr
    {κ : Type*} [Fintype ι] [Fintype κ]
    {size₁ : ι → ℕ} {size₂ : κ → ℕ} {total₁ total₂ : ℕ}
    (σ : FamilySlotShuffleTo size₁ total₁)
    (τ : FamilySlotShuffleTo size₂ total₂)
    (e : ι ≃ κ)
    (hInv : ∀ i j, i ≠ j → σ.blockInversionCount i j = τ.blockInversionCount (e i) (e j))
    (orderσ : ι ≃ Fin (Fintype.card ι))
    (orderτ : κ ≃ Fin (Fintype.card κ))
    (horder : ∀ i j, orderσ i < orderσ j ↔
      orderτ (e i) < orderτ (e j)) :
    σ.orderedBlockInversionCount orderσ =
      τ.orderedBlockInversionCount orderτ := by
  classical
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  refine Finset.sum_equiv (e.prodCongr e) ?_ ?_
  · intro p
    simp [Finset.mem_offDiag]
  · intro p hp
    exact if_congr (horder p.1 p.2) (hInv p.1 p.2 (Finset.mem_offDiag.mp hp).2.2) rfl

/-- Equality of the occupied ambient slots for each block implies equality
of the total ordered inter-block inversion counts, after reindexing the block
names and respecting their chosen orders.

This formulation avoids casts between different block-local `Fin` types
and applies to both graph components and source-partition blocks. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_eq_of_blockSlotSet
    {κ : Type*} [Fintype ι] [Fintype κ]
    {size₁ : ι → ℕ} {size₂ : κ → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size₁ total)
    (τ : FamilySlotShuffleTo size₂ total)
    (e : ι ≃ κ)
    (hset : ∀ i, σ.blockSlotSet i = τ.blockSlotSet (e i))
    (orderσ : ι ≃ Fin (Fintype.card ι))
    (orderτ : κ ≃ Fin (Fintype.card κ))
    (horder : ∀ i j, orderσ i < orderσ j ↔
      orderτ (e i) < orderτ (e j)) :
    σ.orderedBlockInversionCount orderσ =
      τ.orderedBlockInversionCount orderτ :=
  σ.orderedBlockInversionCount_congr τ e
    (fun i j hij => σ.blockInversionCount_eq_of_blockSlotSet τ hij (e.injective.ne hij)
      (hset i) (hset j)) orderσ orderτ horder

/-- For distinct blocks, the two opposite inter-block inversion counts add up
to the total number of pairs of slots between the blocks. -/
theorem FamilySlotShuffleTo.blockInversionCount_add_swap
    {size : ι → ℕ} {total : ℕ} (shuffle : FamilySlotShuffleTo size total)
    (i j : ι) (hij : i ≠ j) :
    shuffle.blockInversionCount i j + shuffle.blockInversionCount j i =
      size i * size j := by
  classical
  rw [shuffle.blockInversionCount_of_ne hij,
    shuffle.blockInversionCount_of_ne hij.symm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _p : Fin (size i), ∑ _q : Fin (size j), (1 : ℕ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hne : shuffle.slotEquiv ⟨i, p⟩ ≠ shuffle.slotEquiv ⟨j, q⟩ :=
        shuffle.slotEquiv.injective.ne (fun h => hij (congrArg Sigma.fst h))
      rcases lt_or_gt_of_ne hne with hlt | hlt <;> simp [hlt, asymm hlt]
    _ = size i * size j := by simp

/-- Changing the reference order changes inversion parity by the sum of the products
of the sizes of the reversed pairs. The first order selects each pair exactly once. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_add_modEq
    [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (r s : ι ≃ Fin (Fintype.card ι)) :
    Nat.ModEq 2 (σ.orderedBlockInversionCount r + σ.orderedBlockInversionCount s)
      (∑ p ∈ (Finset.univ : Finset ι).offDiag,
        if r p.1 < r p.2 then (if s p.2 < s p.1 then size p.1 * size p.2 else 0) else 0) := by
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  rw [← Finset.sum_add_distrib]
  refine finset_sum_offDiag_modEq_of_pair_add_modEq_of_order 2 Finset.univ r r.injective.injOn
    (fun i j => (if r i < r j then σ.blockInversionCount i j else 0) +
      (if s i < s j then σ.blockInversionCount i j else 0))
    (fun i j => if s j < s i then size i * size j else 0) ?_
  intro i _ j _ hr
  have hij : i ≠ j := fun h => hr.ne (congrArg r h)
  rcases lt_or_gt_of_ne (s.injective.ne hij) with hs | hs
  · simp [hr, asymm hr, hs, asymm hs, Nat.ModEq, ← two_mul]
  · simp [hr, asymm hr, hs, asymm hs, Nat.ModEq, σ.blockInversionCount_add_swap i j hij]

/-- An involutive exchange weight is unchanged if every reversed pair contains
an even-sized block. Odd blocks may occur in any number if they keep their relative order. -/
theorem FamilySlotShuffleTo.pow_orderedBlockInversionCount_eq_of_even_reversals
    {R : Type*} [Monoid R] [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) {ζ : R} (hζ : ζ * ζ = 1)
    (r s : ι ≃ Fin (Fintype.card ι))
    (heven : ∀ i j, r i < r j → s j < s i → Even (size i * size j)) :
    ζ ^ σ.orderedBlockInversionCount r = ζ ^ σ.orderedBlockInversionCount s := by
  refine pow_eq_pow_of_modEq (n := 2) ?_ (by simpa only [pow_two] using hζ)
  suffices h : Nat.ModEq 2 (σ.orderedBlockInversionCount r + σ.orderedBlockInversionCount s) 0 by
    unfold Nat.ModEq at h ⊢
    omega
  refine (σ.orderedBlockInversionCount_add_modEq r s).trans (Nat.modEq_zero_iff_dvd.mpr ?_)
  refine Finset.dvd_sum fun p _ => ?_
  split_ifs with hr hs
  · exact (heven _ _ hr hs).two_dvd
  · exact dvd_zero _
  · exact dvd_zero _

end Combinatorics
