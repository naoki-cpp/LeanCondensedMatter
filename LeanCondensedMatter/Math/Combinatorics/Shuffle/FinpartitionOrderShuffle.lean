import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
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
  Combinatorics.FamilyOrders
    (fun B : π.parts => ↥(B : Finset α))
    (fun B : π.parts => (B : Finset α).card)

/-- An order-preserving interleaving of all part-local slots into the ambient slots. -/
abbrev PartShuffle (π : Finpartition s) :=
  Combinatorics.FamilySlotShuffleTo
    (fun B : π.parts => (B : Finset α).card) s.card

/-- Shuffle the ordered fibers of a finite slot family classified by a vertex
partition. The slot map need not be injective or surjective onto the vertices;
parts with no slots are allowed. -/
noncomputable def shuffleOfFibers (π : Finpartition s) {total : ℕ}
    (f : Fin total → α) (hf : ∀ p, f p ∈ s) {size : π.parts → ℕ}
    (e : ∀ B : π.parts, Fin (size B) ≃ {p : Fin total // f p ∈ B.1})
    (hmono : ∀ B, StrictMono (fun p => (e B p).1)) :
    Combinatorics.FamilySlotShuffleTo size total where
  slotEquiv :=
    (Equiv.sigmaCongrRight fun B => (e B).trans
      (Equiv.subtypeEquivRight fun _ => (π.part_eq_iff_mem B.2).symm.trans
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)).trans
      (Equiv.sigmaFiberEquiv (fun p => (⟨π.part (f p), π.part_mem.2 (hf p)⟩ : π.parts)))
  strictMono := hmono

/-- Assemble a global order from part-local orders and an order-preserving shuffle. -/
noncomputable def assembleOrder (π : Finpartition s) (orders : π.PartOrders)
    (shuffle : π.PartShuffle) : Fin s.card ≃ ↥s :=
  Combinatorics.assembleFamilyOrder
    (F := fun B : π.parts => ↥(B : Finset α))
    (size := fun B : π.parts => (B : Finset α).card)
    π.equivSigmaParts orders shuffle

/-- Assembling the orders sends a shuffled slot to its original vertex. -/
theorem assembleOrder_apply_slot (π : Finpartition s) (orders : π.PartOrders)
    (shuffle : π.PartShuffle) (B : π.parts) (i : Fin (B : Finset α).card) :
    π.assembleOrder orders shuffle (shuffle.slotEquiv ⟨B, i⟩) =
      π.equivSigmaParts.symm ⟨B, orders B i⟩ :=
  Combinatorics.assembleFamilyOrder_apply_slot
    (F := fun C : π.parts => ↥(C : Finset α))
    (size := fun C : π.parts => (C : Finset α).card)
    π.equivSigmaParts orders shuffle B i

/-- A global finite-set order is equivalent to part-local orders together with an order-preserving
shuffle of their slots. -/
noncomputable def orderDecompositionEquiv (π : Finpartition s) :
    (Fin s.card ≃ ↥s) ≃ π.PartOrders × π.PartShuffle :=
  Combinatorics.familyOrderDecompositionEquiv
    (F := fun B : π.parts => ↥(B : Finset α))
    (size := fun B : π.parts => (B : Finset α).card)
    (hcard := fun B => Fintype.card_coe (B : Finset α))
    π.equivSigmaParts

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

/-- An increasing shuffle assigns a slot to the part containing its ambient element. -/
theorem mem_shuffleOfIncreasingOrder_blockSlotSet [LinearOrder α]
    (π : Finpartition s) (B : π.parts) (i : Fin s.card) :
    i ∈ π.shuffleOfIncreasingOrder.blockSlotSet B ↔ (s.orderIsoOfFin rfl i).1 ∈ B.1 := by
  rw [Combinatorics.FamilySlotShuffleTo.mem_blockSlotSet, Subtype.ext_iff]
  exact π.part_eq_iff_mem B.2

/-- Reading a shuffled slot in ambient order enumerates its part in increasing order. -/
theorem orderEmbOfFin_shuffleOfIncreasingOrder_slotEquiv [LinearOrder α]
    (π : Finpartition s) (B : π.parts) (j : Fin B.1.card) :
    s.orderEmbOfFin rfl (π.shuffleOfIncreasingOrder.slotEquiv ⟨B, j⟩) =
      B.1.orderEmbOfFin rfl j := by
  apply congrFun (Finset.orderEmbOfFin_unique (s := B.1) rfl
    (f := fun i => s.orderEmbOfFin rfl (π.shuffleOfIncreasingOrder.slotEquiv ⟨B, i⟩)) ?_
    ((s.orderEmbOfFin rfl).strictMono.comp (π.shuffleOfIncreasingOrder.strictMono B))) j
  intro i
  exact (π.mem_shuffleOfIncreasingOrder_blockSlotSet B _).mp
    ((π.shuffleOfIncreasingOrder.mem_blockSlotSet B _).mpr
      (π.shuffleOfIncreasingOrder.owner_slotEquiv ⟨B, i⟩))

/-- For a partition of the full `Fin n` family, the canonical increasing
shuffle occupies precisely the slots belonging to each block. -/
theorem shuffleOfIncreasingOrderFull_blockSlotSet
    {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (B : π.parts) :
    π.shuffleOfIncreasingOrderFull.blockSlotSet B =
        (B : Finset (Fin n)) := by
  let s : Finset (Fin n) := Finset.univ
  let o := s.orderIsoOfFin rfl
  ext x
  let z : ↥s := ⟨x, Finset.mem_univ x⟩
  have hx : Fin.cast (Finset.card_fin n).symm x = o.symm z :=
    Fin.ext (Combinatorics.univ_orderIsoOfFin_symm_val rfl z).symm
  rw [shuffleOfIncreasingOrderFull, Combinatorics.FamilySlotShuffleTo.mem_blockSlotSet,
    Combinatorics.FamilySlotShuffleTo.owner_castTotalEquiv, hx,
    ← Combinatorics.FamilySlotShuffleTo.mem_blockSlotSet, mem_shuffleOfIncreasingOrder_blockSlotSet]
  exact (congrArg (fun y : ↥s => y.1 ∈ B.1) (o.apply_symm_apply z)).to_iff

/-- In the canonical increasing shuffle, block inversions are precisely inversions of the ambient labels. -/
theorem shuffleOfIncreasingOrder_blockInversionCount [LinearOrder α]
    (S : Finset α)
    (σ : Finpartition S) (C D : σ.parts) (hCD : C ≠ D) :
    σ.shuffleOfIncreasingOrder.blockInversionCount C D =
      ∑ x ∈ (C : Finset α),
        ∑ y ∈ (D : Finset α),
          if y < x then (1 : ℕ) else 0 := by
  rw [σ.shuffleOfIncreasingOrder.blockInversionCount_of_ne hCD]
  conv_rhs =>
    rw [← Finset.map_orderEmbOfFin_univ C.1 rfl, ← Finset.map_orderEmbOfFin_univ D.1 rfl]
  simp only [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine if_congr ?_ rfl rfl
  change _ ↔ D.1.orderEmbOfFin rfl j < C.1.orderEmbOfFin rfl i
  rw [← σ.orderEmbOfFin_shuffleOfIncreasingOrder_slotEquiv D j,
    ← σ.orderEmbOfFin_shuffleOfIncreasingOrder_slotEquiv C i, (S.orderEmbOfFin rfl).lt_iff_lt]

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
  exact π.shuffleOfIncreasingOrder.orderedBlockInversionCount_congr
    σ.shuffleOfIncreasingOrder be hInv order orderσ
    (fun B C => by simp [orderσ, Fin.cast_lt_cast])

section Koszul

variable (R : Type*) [Ring R] {ι : Type*} [LinearOrder ι]

/-- Sign of regrouping increasing slots into increasing blocks. The chosen enumeration
of the blocks matters in general, but not when every block has even size. -/
noncomputable def koszulSign {S : Finset ι} (π : Finpartition S) : R :=
  (-1 : R) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts)

/-- Any enumeration computes the same sign for even blocks. -/
theorem koszulSign_eq_of_even {S : Finset ι} (π : Finpartition S)
    (heven : ∀ B : π.parts, Even B.1.card) (order : π.parts ≃ Fin (Fintype.card π.parts)) :
    koszulSign R π = (-1 : R) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount order :=
  π.shuffleOfIncreasingOrder.pow_orderedBlockInversionCount_eq_of_even_reversals
    (ζ := (-1 : R)) (by simp) (Fintype.equivFin π.parts) order (fun B _ _ _ => (heven B).mul_right _)

/-- Increasing reindexing preserves the sign of an even partition. -/
theorem koszulSign_reindexUniv {κ : Type*} [LinearOrder κ] [Fintype κ]
    (S : Finset ι) (e : κ ≃o ↥S) (π : Finpartition (Finset.univ : Finset κ))
    (heven : ∀ B : π.parts, Even B.1.card) :
    koszulSign R π = koszulSign R (reindexUnivEquiv S e.toEquiv π) := by
  let be := reindexUnivPartsEquiv S e.toEquiv π
  let order := Fintype.equivFin π.parts
  rw [koszulSign_eq_of_even R _ ((reindexUniv_forall_part_card S e.toEquiv π Even).mp heven)
    ((be.symm.trans order).trans (finCongr (Fintype.card_congr be)))]
  exact congrArg (fun k : ℕ => (-1 : R) ^ k) (reindexUniv_orderedBlockInversionCount S e π order)

/-- Coarsenings of separated even source blocks have trivial outer Koszul
sign, even when the coarse blocks themselves interleave. Inversions between
two original blocks come in whole even-size batches. -/
theorem koszulSign_eq_one_of_le_of_separated
    {S : Finset ι} (ρ σ : Finpartition S) (hle : ρ ≤ σ)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨
      (∀ x ∈ A.1, ∀ y ∈ B.1, y < x)) :
    koszulSign R σ = 1 := by
  classical
  let fiber (C : σ.parts) := ρ.parts.filter fun A => A ⊆ C.val
  have hfiber (C : σ.parts) {A : Finset ι} (hA : A ∈ fiber C) :
      A ∈ ρ.parts ∧ A ⊆ C.val :=
    Finset.mem_filter.mp hA
  have hcover (C : σ.parts) : (fiber C).biUnion id = C.val := by
    ext x
    constructor
    · intro h
      obtain ⟨A, hA, hx⟩ := Finset.mem_biUnion.mp h
      exact (hfiber C hA).2 hx
    · intro hx
      obtain ⟨A, hA, hxA⟩ := ρ.exists_mem (σ.le C.property hx)
      obtain ⟨D, hD, hAD⟩ := hle hA
      have hDC : D = C.val := σ.eq_of_mem_parts hD C.property (hAD hxA) hx
      exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hDC ▸ hAD⟩, hxA⟩
  have hdis (C : σ.parts) : (fiber C : Set (Finset ι)).PairwiseDisjoint id :=
    ρ.disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  unfold koszulSign
  apply Even.neg_one_pow
  unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
  apply Finset.even_sum
  rintro ⟨C, D⟩ hCD
  have hne : C ≠ D := (Finset.mem_offDiag.mp hCD).2.2
  split
  · rw [shuffleOfIncreasingOrder_blockInversionCount S σ C D hne]
    apply Finset.even_sum
    intro x hx
    obtain ⟨A, hA, hxA⟩ := ρ.exists_mem (σ.le C.property hx)
    rw [← hcover D, Finset.sum_biUnion (hdis D)]
    apply Finset.even_sum
    intro B hB
    have hAB : A ≠ B := by
      intro h
      subst B
      exact hne (Subtype.ext (σ.eq_of_mem_parts C.property D.property hx ((hfiber D hB).2 hxA)))
    change Even (∑ y ∈ B, if y < x then (1 : ℕ) else 0)
    rcases hsep ⟨A, hA⟩ ⟨B, (hfiber D hB).1⟩
      (fun h => hAB (congrArg Subtype.val h)) with hab | hba
    · have hz : (∑ y ∈ B, if y < x then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy => ite_eq_right (not_lt_of_ge (hab x hxA y hy).le)
      rw [hz]
      decide
    · have hc : (∑ y ∈ B, if y < x then (1 : ℕ) else 0) = ∑ _ ∈ B, 1 :=
        Finset.sum_congr rfl fun y hy => ite_eq_left (hba x hxA y hy)
      rw [hc]
      simpa using heven ⟨B, (hfiber D hB).1⟩
  · decide

/-- The indiscrete partition introduces no inversions. -/
theorem koszulSign_top (S : Finset ι) : koszulSign R (⊤ : Finpartition S) = 1 := by
  classical
  haveI : Subsingleton (↥(⊤ : Finpartition S).parts) :=
    ⟨fun B C => Subtype.ext (parts_top_subsingleton S B.2 C.2)⟩
  unfold koszulSign
  rw [Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount_eq_zero_of_subsingleton, pow_zero]

end Koszul

end Finpartition
