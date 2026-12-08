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
  by_cases hij : i = j
  · subst j
    exact shuffle.blockInversionCount_self i
  · rw [shuffle.blockInversionCount_of_ne hij]
    rcases h with hi | hj
    · simp [hi]
    · simp [hj]

/-- The actual ambient positions occupied by one block of a finite-family
shuffle. This set is independent of how the block's local slots are named. -/
noncomputable def FamilySlotShuffleTo.blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) (i : ι) :
    Finset (Fin total) :=
  Finset.univ.image (fun p : Fin (size i) => shuffle.slotEquiv ⟨i, p⟩)

/-- An inter-block inversion count depends only on the two sets of ambient
positions occupied by the blocks, not their local enumerations. -/
theorem FamilySlotShuffleTo.blockInversionCount_eq_sum_blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    {i j : ι} (hij : i ≠ j) :
    shuffle.blockInversionCount i j =
      ∑ x ∈ shuffle.blockSlotSet i,
        ∑ y ∈ shuffle.blockSlotSet j, if y < x then 1 else 0 := by
  classical
  symm
  rw [shuffle.blockInversionCount_of_ne hij]
  unfold FamilySlotShuffleTo.blockSlotSet
  rw [Finset.sum_image (fun p _ q _ h => (shuffle.strictMono i).injective h)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_image (fun q _ r _ h => (shuffle.strictMono j).injective h)]

/-- Reindexing the block names does not change pairwise inversion counts
when each named block occupies the same ambient positions.

The two shuffle families may have *different local slot sizes*; no casts
between their dependent slot types are needed. -/
theorem FamilySlotShuffleTo.blockInversionCount_eq_of_blockSlotSet
    {κ : Type*} {size₁ : ι → ℕ} {size₂ : κ → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size₁ total)
    (τ : FamilySlotShuffleTo size₂ total)
    (e : ι ≃ κ)
    (hset : ∀ i, σ.blockSlotSet i = τ.blockSlotSet (e i))
    (i j : ι) :
    σ.blockInversionCount i j = τ.blockInversionCount (e i) (e j) := by
  by_cases hij : i = j
  · subst j
    simp
  · rw [σ.blockInversionCount_eq_sum_blockSlotSet hij,
      τ.blockInversionCount_eq_sum_blockSlotSet (e.injective.ne hij),
      hset i, hset j]

/-- Casting the ambient finite slot count preserves the number of
inversions between any two distinct blocks, since the cast preserves
the ambient linear order. -/
theorem FamilySlotShuffleTo.castTotalEquiv_blockInversionCount
    {size : ι → ℕ} {m n : ℕ}
    (shuffle : FamilySlotShuffleTo size m) (h : m = n) (i j : ι) :
    ((FamilySlotShuffleTo.castTotalEquiv h) shuffle).blockInversionCount i j =
      shuffle.blockInversionCount i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp
  · rw [((FamilySlotShuffleTo.castTotalEquiv h) shuffle).blockInversionCount_of_ne hij,
      shuffle.blockInversionCount_of_ne hij]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    change (if (Fin.castOrderIso h) (shuffle.slotEquiv ⟨j, q⟩) <
        (Fin.castOrderIso h) (shuffle.slotEquiv ⟨i, p⟩) then 1 else 0) = _
    exact if_congr (Fin.castOrderIso h).lt_iff_lt rfl rfl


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
  classical
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  apply Finset.sum_congr rfl
  intro p _
  rw [shuffle.castTotalEquiv_blockInversionCount h p.1 p.2]

/-- Pointwise modular agreement of inter-block inversion counts transports to the total ordered
inter-block inversion count for the same block order. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_blockInversionCount_modEq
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

/-- If the selected slots precede the remaining vertex fibers, only the
selected-slot inversions contribute modulo two. Each remaining vertex may
have its own even-sized leg type, including an empty one. Comparisons between
distinct blocks' remaining vertices depend only on vertex rank. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers
    [Fintype ι] {size ext : ι → ℕ} {total totalExt : ℕ}
    {V : ι → Type*} {L : ∀ i, V i → Type*}
    [∀ i, Finite (V i)] [∀ i v, Fintype (L i v)]
    {κ : Type*} [LinearOrder κ]
    (σ : FamilySlotShuffleTo size total) (τ : FamilySlotShuffleTo ext totalExt)
    (order : ι ≃ Fin (Fintype.card ι))
    (e : ∀ i, (Fin (ext i) ⊕ (Σ v : V i, L i v)) ≃ Fin (size i))
    (hcard : ∀ i v, 2 ∣ Fintype.card (L i v))
    (rank : ∀ i, V i → κ)
    (hext : ∀ i j, i ≠ j → ∀ p q,
      (σ.slotEquiv ⟨j, e j (.inl q)⟩ < σ.slotEquiv ⟨i, e i (.inl p)⟩) ↔
        τ.slotEquiv ⟨j, q⟩ < τ.slotEquiv ⟨i, p⟩)
    (hprefix : ∀ i j (p : Fin (ext i)) (v : V j) (q : L j v),
      σ.slotEquiv ⟨i, e i (.inl p)⟩ < σ.slotEquiv ⟨j, e j (.inr ⟨v, q⟩)⟩)
    (hint : ∀ i j, i ≠ j → ∀ (v : V i) (w : V j) (p : L i v) (q : L j w),
      (σ.slotEquiv ⟨j, e j (.inr ⟨w, q⟩)⟩ <
        σ.slotEquiv ⟨i, e i (.inr ⟨v, p⟩)⟩) ↔ rank j w < rank i v) :
    Nat.ModEq 2 (σ.orderedBlockInversionCount order) (τ.orderedBlockInversionCount order) := by
  classical
  letI : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite (V i)
  apply σ.orderedBlockInversionCount_modEq_of_blockInversionCount_modEq τ order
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
  have hremaining : 2 ∣ ∑ p : Σ v : V i, L i v, ∑ q, f (.inr p) q := by
    refine Fintype.dvd_sum_equiv_sigma_of_dvd_card (Equiv.refl _) _ ?_ (hcard i)
    rintro ⟨v, p⟩ ⟨w, r⟩ h
    change v = w at h
    subst w
    apply Finset.sum_congr rfl
    intro q _
    rcases q with q | ⟨w, q⟩
    · simp only [f, hprefix j i q v p, hprefix j i q v r, ite_true]
    · simp only [f, hint i j hij v w p q, hint i j hij v w r q]
  rw [hselected]
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hremaining, add_zero, Nat.mod_mod]

/-- Transport the total ordered inter-block inversion count along a block equivalence
preserving pairwise inversion counts and the chosen block order. The ambient slot
counts may differ. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_eq_of_blockInversionCount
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
  refine Finset.sum_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _,
        e.injective.ne (Finset.mem_offDiag.mp hp).2.2⟩
  · intro p _ q _ heq
    exact Prod.ext (e.injective (congrArg Prod.fst heq))
      (e.injective (congrArg Prod.snd heq))
  · intro q hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_, ?_⟩
    · refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      intro h
      apply (Finset.mem_offDiag.mp hq).2.2
      simpa using congrArg e h
    · ext <;> simp
  · intro p hp
    simp only [horder p.1 p.2, hInv p.1 p.2 (Finset.mem_offDiag.mp hp).2.2]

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
  σ.orderedBlockInversionCount_eq_of_blockInversionCount τ e
    (fun i j _ => σ.blockInversionCount_eq_of_blockSlotSet τ e hset i j) orderσ orderτ horder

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
  have hswap :
      (∑ p : Fin (size j), ∑ q : Fin (size i),
        if shuffle.slotEquiv ⟨i, q⟩ < shuffle.slotEquiv ⟨j, p⟩ then 1 else 0) =
        (∑ p : Fin (size i), ∑ q : Fin (size j),
          if shuffle.slotEquiv ⟨i, p⟩ < shuffle.slotEquiv ⟨j, q⟩ then 1 else 0) := by
    rw [Finset.sum_comm]
  rw [hswap]
  calc
    _ = ∑ p : Fin (size i), ∑ q : Fin (size j),
          ((if shuffle.slotEquiv ⟨j, q⟩ < shuffle.slotEquiv ⟨i, p⟩ then 1 else 0) +
            (if shuffle.slotEquiv ⟨i, p⟩ < shuffle.slotEquiv ⟨j, q⟩ then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_add_distrib]
    _ = ∑ _p : Fin (size i), ∑ _q : Fin (size j), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      have htag : (⟨i, p⟩ : Σ k, Fin (size k)) ≠ ⟨j, q⟩ := by
        intro h
        exact hij (congrArg Sigma.fst h)
      have hne : shuffle.slotEquiv ⟨i, p⟩ ≠ shuffle.slotEquiv ⟨j, q⟩ :=
        shuffle.slotEquiv.injective.ne htag
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp [hlt, (asymm hlt)]
      · simp [hlt, (asymm hlt)]
    _ = size i * size j := by simp

/-- When every block has even size, the inter-block inversion parity is
independent of the arbitrary order used to list the blocks. -/
theorem FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_sizes
    [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (order₁ order₂ : ι ≃ Fin (Fintype.card ι))
    (heven : ∀ i, Even (size i)) :
    Nat.ModEq 2
      (shuffle.orderedBlockInversionCount order₁)
      (shuffle.orderedBlockInversionCount order₂) := by
  classical
  have hflip (i j : ι) (hij : i ≠ j) :
      Nat.ModEq 2 (shuffle.blockInversionCount i j)
        (shuffle.blockInversionCount j i) := by
    have hsum := shuffle.blockInversionCount_add_swap i j hij
    have hprod := Nat.even_iff.mp ((heven i).mul_right (size j))
    change shuffle.blockInversionCount i j % 2 =
      shuffle.blockInversionCount j i % 2
    omega
  unfold FamilySlotShuffleTo.orderedBlockInversionCount
  refine finset_sum_offDiag_modEq_of_pair_add_modEq 2 (Finset.univ : Finset ι)
    (fun i j => if order₁ i < order₁ j then shuffle.blockInversionCount i j else 0)
    (fun i j => if order₂ i < order₂ j then shuffle.blockInversionCount i j else 0)
    ?_
  intro i _ j _ hij
  rcases lt_or_gt_of_ne (order₁.injective.ne hij) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (order₂.injective.ne hij) with h₂ | h₂
  · simpa [h₁, h₂, (asymm h₁), (asymm h₂)] using
      (Nat.ModEq.refl (n := 2) (shuffle.blockInversionCount i j))
  · simpa [h₁, h₂, (asymm h₁), (asymm h₂)] using hflip i j hij
  · simpa [h₁, h₂, (asymm h₁), (asymm h₂)] using (hflip i j hij).symm
  · simpa [h₁, h₂, (asymm h₁), (asymm h₂)] using
      (Nat.ModEq.refl (n := 2) (shuffle.blockInversionCount j i))

/-- The regrouping weight of even-sized blocks is independent of block order
for any involutive exchange scalar. -/
theorem FamilySlotShuffleTo.pow_orderedBlockInversionCount_eq_of_even_sizes
    {R : Type*} [Monoid R] [Fintype ι] {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) {ζ : R} (hζ : ζ * ζ = 1)
    (order₁ order₂ : ι ≃ Fin (Fintype.card ι)) (heven : ∀ i, Even (size i)) :
    ζ ^ shuffle.orderedBlockInversionCount order₁ =
      ζ ^ shuffle.orderedBlockInversionCount order₂ :=
  pow_eq_pow_of_modEq (n := 2)
    (shuffle.orderedBlockInversionCount_modEq_of_even_sizes order₁ order₂ heven)
    (by simpa only [pow_two] using hζ)

end Combinatorics
