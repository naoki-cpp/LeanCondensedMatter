import LeanCondensedMatter.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Combinatorics.SetPartition.Refinement
import LeanCondensedMatter.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Set

set_option linter.style.header false

/-!
# Orders and shuffles over finite partitions

A global ordering of a finite set canonically decomposes into an ordering on every part of a finite
partition together with an order-preserving shuffle of the part-local slots.  This module contains
only the finite combinatorics of that decomposition; no diagram, graph, or particle-statistics
structure is involved.
-/

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- An ordering of the elements in every part of a finite partition. -/
abbrev PartOrders (π : Finpartition s) :=
  Combinatorics.FamilyOrdersOf
    (fun B : π.parts => ↥(B : Finset α))
    (fun B : π.parts => (B : Finset α).card)

/-- An order-preserving interleaving of all part-local slots into the ambient slots. -/
abbrev PartShuffle (π : Finpartition s) :=
  Combinatorics.FamilySlotShuffleTo
    (fun B : π.parts => (B : Finset α).card) s.card

/-- The disjoint union of part-local slots, identified with the ambient finite set using the chosen
local order on every part. -/
noncomputable def partEquiv (π : Finpartition s) (orders : π.PartOrders) :
    (Σ B : π.parts, Fin (B : Finset α).card) ≃ ↥s :=
  (Equiv.sigmaCongrRight fun B => orders B).trans π.equivSigmaParts.symm

/-- Assemble a global order from part-local orders and an order-preserving shuffle. -/
noncomputable def assembleOrder (π : Finpartition s) (orders : π.PartOrders)
    (shuffle : π.PartShuffle) : Fin s.card ≃ ↥s :=
  Combinatorics.assembleFamilyOrderOfSize
    (F := fun B : π.parts => ↥(B : Finset α))
    (size := fun B : π.parts => (B : Finset α).card)
    π.equivSigmaParts orders shuffle

/-- Assembling the orders sends a shuffled slot to its original vertex. -/
theorem assembleOrder_apply_slot (π : Finpartition s) (orders : π.PartOrders)
    (shuffle : π.PartShuffle) (B : π.parts) (i : Fin (B : Finset α).card) :
    π.assembleOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩) =
      π.equivSigmaParts.symm ⟨B, orders B i⟩ := by
  apply (π.assembleOrder orders shuffle).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (Combinatorics.assembleFamilyOrderOfSize_symm_apply
    (F := fun C : π.parts => ↥(C : Finset α))
    (size := fun C : π.parts => (C : Finset α).card)
    π.equivSigmaParts orders shuffle B i).symm

/-- A global finite-set order is equivalent to part-local orders together with an order-preserving
shuffle of their slots. -/
noncomputable def orderDecompositionEquiv (π : Finpartition s) :
    (Fin s.card ≃ ↥s) ≃ π.PartOrders × π.PartShuffle :=
  Combinatorics.familyOrderDecompositionEquivOfSize
    (F := fun B : π.parts => ↥(B : Finset α))
    (size := fun B : π.parts => (B : Finset α).card)
    (hcard := fun B => Fintype.card_coe (B : Finset α))
    π.equivSigmaParts

/-- The canonical family of part-local orders induced by an ambient order. -/
noncomputable def partOrdersOfOrder (π : Finpartition s) (order : Fin s.card ≃ ↥s) :
    π.PartOrders :=
  (π.orderDecompositionEquiv order).1

/-- The canonical partition shuffle preserves the increasing order of
elements within each block. -/
noncomputable def shuffleOfIncreasingOrder [LinearOrder α]
    (π : Finpartition s) : π.PartShuffle :=
  (π.orderDecompositionEquiv (s.orderIsoOfFin rfl).toEquiv).2

/-- The increasing partition shuffle on a full finite index type, with its ambient size normalized. -/
noncomputable def shuffleOfIncreasingOrderFull {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Combinatorics.FamilySlotShuffleTo (fun B : π.parts => (B : Finset (Fin n)).card) n :=
  (Combinatorics.FamilySlotShuffleTo.castTotalEquiv (by simp)) π.shuffleOfIncreasingOrder

theorem shuffleOfIncreasingOrderFull_orderedBlockInversionCount {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)))
    (order : π.parts ≃ Fin (Fintype.card π.parts)) :
    π.shuffleOfIncreasingOrderFull.orderedBlockInversionCount order =
      π.shuffleOfIncreasingOrder.orderedBlockInversionCount order :=
  π.shuffleOfIncreasingOrder.castTotalEquiv_orderedBlockInversionCount (by simp) order

/-- For a partition of the full `Fin n` family, the canonical increasing
shuffle occupies precisely the slots belonging to each block. -/
theorem shuffleOfIncreasingOrderFull_blockSlotSet
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (B : π.parts) :
    π.shuffleOfIncreasingOrderFull.blockSlotSet B =
        (B : Finset (Fin n)) := by
  classical
  let s : Finset (Fin n) := Finset.univ
  let o : Fin s.card ≃ ↥s := (s.orderIsoOfFin rfl).toEquiv
  let orders := π.partOrdersOfOrder o
  let hcard : s.card = n := by simp [s]
  have ho (z : ↥s) : Fin.cast hcard (o.symm z) = z.1 := by
    apply Fin.ext
    exact Combinatorics.univ_orderIsoOfFin_symm_val rfl z
  have hslot (i : Fin (B : Finset (Fin n)).card) :
      π.shuffleOfIncreasingOrderFull.slotEquiv ⟨B, i⟩ =
        (orders B i).1 := by
    calc
      _ = Fin.cast hcard (o.symm (π.equivSigmaParts.symm ⟨B, orders B i⟩)) := rfl
      _ = (π.equivSigmaParts.symm ⟨B, orders B i⟩).1 := ho _
      _ = (orders B i).1 := rfl
  ext x
  simp only [Combinatorics.FamilySlotShuffleTo.blockSlotSet, Finset.mem_image,
    Finset.mem_univ, true_and, hslot]
  constructor
  · rintro ⟨i, hi⟩
    simpa [hi] using (orders B i).2
  · intro hx
    exact ⟨(orders B).symm ⟨x, hx⟩, by simp⟩

/-- The positions of a block in the increasing-order shuffle are the preimage of that block. -/
theorem shuffleOfIncreasingOrder_blockSlotSet [LinearOrder α]
    (S : Finset α)
    (σ : Finpartition S) (B : σ.parts) :
    σ.shuffleOfIncreasingOrder.blockSlotSet B =
      Finset.univ.filter (fun i : Fin S.card =>
        ((S.orderIsoOfFin rfl) i).1 ∈ (B : Finset α)) := by
  classical
  let o : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let orders := σ.partOrdersOfOrder o
  have hslot (j : Fin (B : Finset α).card) :
      σ.shuffleOfIncreasingOrder.slotEquiv ⟨B, j⟩ =
        o.symm (σ.equivSigmaParts.symm ⟨B, orders B j⟩) := by
    rfl
  ext i
  simp only [Combinatorics.FamilySlotShuffleTo.blockSlotSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj, hslot]
    change (o (o.symm (σ.equivSigmaParts.symm ⟨B, orders B j⟩))).1 ∈
      (B : Finset α)
    simpa [Finpartition.equivSigmaParts] using (orders B j).2
  · intro hi
    let t : ↥(B : Finset α) :=
      ⟨((S.orderIsoOfFin rfl) i).1, hi⟩
    let j := (orders B).symm t
    refine ⟨j, ?_⟩
    rw [hslot]
    have ht : σ.equivSigmaParts.symm ⟨B, orders B j⟩ = o i := by
      apply Subtype.ext
      change (orders B j).1 = (o i).1
      simp [j, t, o]
    rw [ht]
    exact o.symm_apply_apply i

/-- In the canonical increasing shuffle, block inversions are precisely inversions of the ambient labels. -/
theorem shuffleOfIncreasingOrder_blockInversionCount [LinearOrder α]
    (S : Finset α)
    (σ : Finpartition S) (C D : σ.parts) (hCD : C ≠ D) :
    σ.shuffleOfIncreasingOrder.blockInversionCount C D =
      ∑ x ∈ (C : Finset α),
        ∑ y ∈ (D : Finset α),
          if y < x then (1 : ℕ) else 0 := by
  classical
  let o := S.orderIsoOfFin rfl
  let emb : Fin S.card ↪ α :=
    ⟨fun i => (o i).1, fun i j h => o.injective (Subtype.ext h)⟩
  let idx (T : Finset α) : Finset (Fin S.card) :=
    Finset.univ.filter (fun i => emb i ∈ T)
  have hmem (T : σ.parts) : (idx T.1).map emb = (T : Finset α) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      let i := o.symm ⟨x, σ.le T.2 hx⟩
      have hi : emb i = x := by
        change (o (o.symm ⟨x, σ.le T.2 hx⟩)).1 = x
        simp
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hi.symm ▸ hx⟩, hi⟩
  have horder (i j : Fin S.card) : emb j < emb i ↔ j < i := o.lt_iff_lt
  rw [σ.shuffleOfIncreasingOrder.blockInversionCount_eq_sum_blockSlotSet hCD,
    shuffleOfIncreasingOrder_blockSlotSet S σ C,
    shuffleOfIncreasingOrder_blockSlotSet S σ D]
  change (∑ x ∈ idx C.1, ∑ y ∈ idx D.1, if y < x then 1 else 0) = _
  calc
    _ = ∑ x ∈ idx C.1, ∑ y ∈ idx D.1,
          if emb y < emb x then 1 else 0 := by
      simp only [horder]
    _ = ∑ x ∈ (idx C.1).map emb,
          ∑ y ∈ (idx D.1).map emb, if y < x then 1 else 0 := by
      simp only [Finset.sum_map]
    _ = _ := by rw [hmem C, hmem D]

/-- Increasing reindexing of a partition preserves its ordered inter-block inversion
count when the block order is transported along the induced block equivalence. -/
theorem reindexUniv_orderedBlockInversionCount
    {ι β : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder β]
    (S : Finset β) (e : ι ≃o ↥S)
    (π : Finpartition (Finset.univ : Finset ι))
    (order : π.parts ≃ Fin (Fintype.card π.parts)) :
    let σ := reindexUnivEquiv S e.toEquiv π
    let be := reindexUnivPartsEquiv S e.toEquiv π
    π.shuffleOfIncreasingOrder.orderedBlockInversionCount order =
      σ.shuffleOfIncreasingOrder.orderedBlockInversionCount
        ((be.symm.trans order).trans (finCongr (Fintype.card_congr be))) := by
  classical
  let σ := reindexUnivEquiv S e.toEquiv π
  let be : π.parts ≃ σ.parts := reindexUnivPartsEquiv S e.toEquiv π
  let emb : ι ↪ β :=
    ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  let orderσ : σ.parts ≃ Fin (Fintype.card σ.parts) :=
    (be.symm.trans order).trans (finCongr (Fintype.card_congr be))
  have hInv (B C : π.parts) (hBC : B ≠ C) :
      π.shuffleOfIncreasingOrder.blockInversionCount B C =
        σ.shuffleOfIncreasingOrder.blockInversionCount (be B) (be C) := by
    rw [shuffleOfIncreasingOrder_blockInversionCount _ π B C hBC,
      shuffleOfIncreasingOrder_blockInversionCount S σ (be B) (be C)
        (be.injective.ne hBC)]
    change (∑ x ∈ B.1, ∑ y ∈ C.1, if y < x then (1 : ℕ) else 0) =
      ∑ x ∈ B.1.map emb, ∑ y ∈ C.1.map emb, if y < x then 1 else 0
    have hlt (i j : ι) : emb i < emb j ↔ i < j := e.lt_iff_lt
    simp only [Finset.sum_map, hlt]
  exact π.shuffleOfIncreasingOrder.orderedBlockInversionCount_eq_of_blockInversionCount
    σ.shuffleOfIncreasingOrder be hInv order orderσ
    (fun B C => by simp [orderσ, Fin.cast_lt_cast])

/-- Summing a weight over all global orders factors through component-local order sums whenever,
for each fixed family of local orders, the shuffle sum is a common scalar times the product of
the corresponding local weights. -/
theorem sum_order_eq_mul_prod_sum_partOrders
    {R : Type*} [CommSemiring R]
    (π : Finpartition s)
    (globalWeight : (Fin s.card ≃ ↥s) → R)
    (localWeight :
      ∀ B : π.parts, (Fin (B : Finset α).card ≃ ↥(B : Finset α)) → R)
    (c : R)
    (hshuffle : ∀ orders : π.PartOrders,
      (∑ shuffle : π.PartShuffle, globalWeight (π.assembleOrder orders shuffle)) =
        c * ∏ B : π.parts, localWeight B (orders B)) :
    (∑ order : Fin s.card ≃ ↥s, globalWeight order) =
      c * ∏ B : π.parts,
        ∑ order : Fin (B : Finset α).card ≃ ↥(B : Finset α),
          localWeight B order := by
  classical
  calc
    (∑ order : Fin s.card ≃ ↥s, globalWeight order) =
        ∑ x : π.PartOrders × π.PartShuffle,
          globalWeight (π.assembleOrder x.1 x.2) := by
      rw [← Equiv.sum_comp (π.orderDecompositionEquiv).symm]
      rfl
    _ = ∑ orders : π.PartOrders,
          ∑ shuffle : π.PartShuffle,
            globalWeight (π.assembleOrder orders shuffle) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ orders : π.PartOrders,
          c * ∏ B : π.parts, localWeight B (orders B) := by
      apply Fintype.sum_congr
      intro orders
      exact hshuffle orders
    _ = c * ∑ orders : π.PartOrders,
          ∏ B : π.parts, localWeight B (orders B) := by
      rw [Finset.mul_sum]
    _ = c * ∏ B : π.parts,
          ∑ order : Fin (B : Finset α).card ≃ ↥(B : Finset α),
            localWeight B order := by
      congr 1
      simpa using
        (Finset.prod_univ_sum
          (fun B : π.parts =>
            (Finset.univ :
              Finset (Fin (B : Finset α).card ≃ ↥(B : Finset α))))
          localWeight).symm

private theorem sum_offDiag_eq_sum_sum {ι : Type*} [Fintype ι] (f : ι → ι → ℕ)
    (h : ∀ i, f i i = 0) :
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, f p.1 p.2) = ∑ i, ∑ j, f i j := by
  classical
  rw [← Fintype.sum_prod_type]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have he : p.1 = p.2 := by
    by_contra hn
    exact hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hn⟩)
  rw [he, h]

private theorem orderedBlockInversionCount_eq_sum_sum [LinearOrder α]
    (π : Finpartition s) (o : π.parts ≃ Fin (Fintype.card π.parts)) :
    π.shuffleOfIncreasingOrder.orderedBlockInversionCount o =
      ∑ B : π.parts, ∑ C : π.parts,
        if o B < o C then ∑ x ∈ B.1, ∑ y ∈ C.1, if y < x then (1 : ℕ) else 0
        else 0 := by
  classical
  unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
  rw [sum_offDiag_eq_sum_sum _ (fun B => by simp)]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro C _
  split_ifs with h
  · exact shuffleOfIncreasingOrder_blockInversionCount s π B C
      (fun he => lt_irrefl _ (he ▸ h))
  · rfl

-- The only relevant data are the two orientations of each unordered block pair.
-- No linear order or enumeration of the refined blocks has to be constructed.
private theorem pow_orderedBlockInversionCount_eq_pow_sum_of_orientation
    [LinearOrder α] {M : Type*} [Monoid M]
    (π : Finpartition s) (o : π.parts ≃ Fin (Fintype.card π.parts))
    (r : π.parts → π.parts → Prop) [DecidableRel r]
    (hirr : ∀ B, ¬ r B B)
    (horient : ∀ B C, B ≠ C → r B C ↔ ¬ r C B)
    (heven : ∀ B : π.parts, Even (B : Finset α).card)
    {ζ : M} (hζ : ζ * ζ = 1) :
    ζ ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount o =
      ζ ^ (∑ B : π.parts, ∑ C : π.parts,
        if r B C then ∑ x ∈ B.1, ∑ y ∈ C.1, if y < x then (1 : ℕ) else 0
        else 0) := by
  classical
  let sh := π.shuffleOfIncreasingOrder
  let inv (B C : π.parts) := ∑ x ∈ B.1, ∑ y ∈ C.1, if y < x then (1 : ℕ) else 0
  apply Combinatorics.pow_eq_of_mod_two_eq hζ
  unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
  rw [← sum_offDiag_eq_sum_sum (fun B C => if r B C then inv B C else 0)
    (fun B => by simp [hirr B])]
  apply Combinatorics.finset_sum_offDiag_modEq_of_pair_add_modEq
  intro B _ C _ hne
  have hBC := shuffleOfIncreasingOrder_blockInversionCount s π B C hne
  have hCB := shuffleOfIncreasingOrder_blockInversionCount s π C B hne.symm
  have hswap := sh.blockInversionCount_add_swap B C hne
  have hp := Nat.even_iff.mp ((heven B).mul_right C.1.card)
  have hflip : Nat.ModEq 2 (sh.blockInversionCount B C) (sh.blockInversionCount C B) := by
    change sh.blockInversionCount B C % 2 = sh.blockInversionCount C B % 2
    omega
  change Nat.ModEq 2
    ((if o B < o C then sh.blockInversionCount B C else 0) +
      if o C < o B then sh.blockInversionCount C B else 0)
    ((if r B C then inv B C else 0) + if r C B then inv C B else 0)
  change sh.blockInversionCount B C = inv B C at hBC
  change sh.blockInversionCount C B = inv C B at hCB
  rw [← hBC, ← hCB]
  rcases lt_or_gt_of_ne (o.injective.ne hne) with ho | ho <;>
    by_cases hr : r B C
  · simp [ho, asymm ho, hr, show ¬ r C B from (horient B C hne).mp hr]
  · have hr' : r C B := (horient C B hne.symm).mpr hr
    simpa [ho, asymm ho, hr, hr'] using hflip
  · have hr' := (horient B C hne).mp hr
    simpa [ho, asymm ho, hr, hr'] using hflip.symm
  · have hr' : r C B := (horient C B hne.symm).mpr hr
    simp [ho, asymm ho, hr, hr']

private theorem sum_parts_elements {A : Finset α} (π : Finpartition A) (f : α → ℕ) :
    (∑ B : π.parts, ∑ x ∈ B.1, f x) = ∑ x ∈ A, f x := by
  classical
  rw [Finset.sum_coe_sort π.parts (fun B => ∑ x ∈ B, f x),
    ← Finset.sum_biUnion π.disjoint, π.biUnion_parts]

private theorem sum_block_pairs_elements {A B : Finset α}
    (P : Finpartition A) (Q : Finpartition B) (f : α → α → ℕ) :
    (∑ C : P.parts, ∑ D : Q.parts, ∑ x ∈ C.1, ∑ y ∈ D.1, f x y) =
      ∑ x ∈ A, ∑ y ∈ B, f x y := by
  classical
  calc
    _ = ∑ C : P.parts, ∑ x ∈ C.1, ∑ D : Q.parts, ∑ y ∈ D.1, f x y := by
      apply Finset.sum_congr rfl
      intro C _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [sum_parts_elements]

/-- The inversion weight of a refined partition is the product of the coarse
inversion weight and the weights of its independent refinements. An involutive
exchange scalar and even refined blocks make the result independent of the
arbitrary block enumerations. -/
theorem pow_orderedBlockInversionCount_bind [LinearOrder α]
    {M : Type*} [CommMonoid M] (σ : Finpartition s)
    (Q : ∀ B : σ.parts, Finpartition (B : Finset α))
    (heven : ∀ (B : σ.parts) (C : (Q B).parts), Even (C : Finset α).card)
    {ζ : M} (hζ : ζ * ζ = 1) :
    ζ ^ (σ.bind fun B hB => Q ⟨B, hB⟩).shuffleOfIncreasingOrder.orderedBlockInversionCount
        (Fintype.equivFin _) =
      ζ ^ σ.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin _) *
        ∏ B : σ.parts, ζ ^ (Q B).shuffleOfIncreasingOrder.orderedBlockInversionCount
          (Fintype.equivFin _) := by
  classical
  let π := σ.bind fun B hB => Q ⟨B, hB⟩
  let o := Fintype.equivFin σ.parts
  let u (B : σ.parts) := Fintype.equivFin (Q B).parts
  let f : (Σ B : σ.parts, ↥(Q B).parts) → π.parts := fun t =>
    ⟨t.2.1, Finpartition.mem_bind.mpr ⟨t.1.1, t.1.2, t.2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨B, C⟩ ⟨D, E⟩ h
      have hCE : C.1 = E.1 := congrArg Subtype.val h
      have hBD : B = D := by
        apply Subtype.ext
        exact eq_of_inf_ne_bot B.2 D.2 ((Q B).le C.2)
          (hCE.symm ▸ (Q D).le E.2) ((Q B).ne_bot C.2)
      subst D
      have h : C = E := Subtype.ext hCE
      subst E
      rfl
    · intro C
      obtain ⟨B, hB, hC⟩ := Finpartition.mem_bind.mp C.2
      exact ⟨⟨⟨B, hB⟩, ⟨C.1, hC⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f hf
  let before (p q : Σ B : σ.parts, ↥(Q B).parts) : Prop :=
    o p.1 < o q.1 ∨ p.1 = q.1 ∧ (u p.1 p.2).val < (u q.1 q.2).val
  have hirr (p : Σ B : σ.parts, ↥(Q B).parts) : ¬ before p p := by
    simp [before]
  have horient (p q : Σ B : σ.parts, ↥(Q B).parts) (hne : p ≠ q) :
      before p q ↔ ¬ before q p := by
    rcases p with ⟨B, C⟩
    rcases q with ⟨D, E⟩
    by_cases h : B = D
    · subst D
      have hn : C ≠ E := fun h => hne (by cases h; rfl)
      have hval : (u B C).val ≠ (u B E).val :=
        fun h => hn ((u B).injective (Fin.ext h))
      simp only [before, lt_irrefl, false_or, true_and]
      rcases lt_or_gt_of_ne hval with hlt | hlt <;> simp [hlt, asymm hlt]
    · have hn : o B ≠ o D := o.injective.ne h
      simp only [before, h, h.symm, false_and, or_false]
      rcases lt_or_gt_of_ne hn with hlt | hlt <;> simp [hlt, asymm hlt]
  have hπ (C : π.parts) : Even (C : Finset α).card := by
    obtain ⟨B, hB, hC⟩ := Finpartition.mem_bind.mp C.2
    exact heven ⟨B, hB⟩ ⟨C.1, hC⟩
  let inv (A B : Finset α) := ∑ x ∈ A, ∑ y ∈ B, if y < x then (1 : ℕ) else 0
  let localInv (B : σ.parts) := ∑ C : (Q B).parts, ∑ D : (Q B).parts,
    if u B C < u B D then inv C.1 D.1 else 0
  let cross := ∑ B : σ.parts, ∑ D : σ.parts, if o B < o D then inv B.1 D.1 else 0
  change ζ ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin _) =
    ζ ^ σ.shuffleOfIncreasingOrder.orderedBlockInversionCount o *
      ∏ B : σ.parts, ζ ^ (Q B).shuffleOfIncreasingOrder.orderedBlockInversionCount (u B)
  rw [pow_orderedBlockInversionCount_eq_pow_sum_of_orientation π (Fintype.equivFin _)
    (fun C D => before (e.symm C) (e.symm D))
    (fun C => hirr (e.symm C))
    (fun C D h => horient (e.symm C) (e.symm D) (e.symm.injective.ne h)) hπ hζ]
  have hsum :
      (∑ C : π.parts, ∑ D : π.parts,
        if before (e.symm C) (e.symm D) then inv C.1 D.1 else 0) =
      cross + ∑ B : σ.parts, localInv B := by
    calc
      _ = ∑ p : Σ B : σ.parts, ↥(Q B).parts,
          ∑ q : Σ B : σ.parts, ↥(Q B).parts,
            if before p q then inv p.2.1 q.2.1 else 0 := by
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro q _
        simp only [Equiv.symm_apply_apply] <;> rfl
      _ = ∑ B : σ.parts, ∑ D : σ.parts,
          ((if o B < o D then inv B.1 D.1 else 0) +
            if B = D then localInv B else 0) := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro B _
        simp_rw [Fintype.sum_sigma]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro D _
        by_cases h : B = D
        · subst D
          simp [before, localInv]
        · by_cases hlt : o B < o D
          · simp only [before, hlt, true_or, ite_eq_left, h, ite_false, add_zero]
            exact sum_block_pairs_elements (Q B) (Q D) (fun x y => if y < x then 1 else 0)
          · simp [before, hlt, h]
      _ = _ := by
        simp only [Finset.sum_add_distrib, cross, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change ζ ^ (∑ C : π.parts, ∑ D : π.parts,
    if before (e.symm C) (e.symm D) then inv C.1 D.1 else 0) = _
  rw [hsum, pow_add, orderedBlockInversionCount_eq_sum_sum]
  change ζ ^ cross * ζ ^ (∑ B : σ.parts, localInv B) = _
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro B _
  rw [orderedBlockInversionCount_eq_sum_sum] <;> rfl

end Finpartition
