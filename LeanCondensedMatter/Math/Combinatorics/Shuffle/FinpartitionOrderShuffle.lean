import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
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

/-- The slots occupied by a partition fiber are precisely the slots mapping into its block. -/
theorem shuffleOfFibers_blockSlotSet (π : Finpartition s) {total : ℕ}
    (f : Fin total → α) (hf : ∀ p, f p ∈ s) {size : π.parts → ℕ}
    (e : ∀ B : π.parts, Fin (size B) ≃ {p : Fin total // f p ∈ B.1})
    (hmono : ∀ B, StrictMono (fun p => (e B p).1)) (B : π.parts) :
    (π.shuffleOfFibers f hf e hmono).blockSlotSet B =
      Finset.univ.filter (fun p => f p ∈ B.1) := by
  classical
  ext p
  change p ∈ Finset.univ.image (fun i : Fin (size B) => (e B i).1) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e B i).2, fun hp =>
    ⟨(e B).symm ⟨p, hp⟩, congrArg Subtype.val ((e B).apply_symm_apply ⟨p, hp⟩)⟩⟩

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
      π.equivSigmaParts.symm ⟨B, orders B i⟩ :=
  Combinatorics.assembleFamilyOrderOfSize_slot
    (F := fun C : π.parts => ↥(C : Finset α))
    (size := fun C : π.parts => (C : Finset α).card)
    π.equivSigmaParts orders shuffle B i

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
  let idx := σ.shuffleOfIncreasingOrder.blockSlotSet
  let orders := σ.partOrdersOfOrder o.toEquiv
  have hmem (T : σ.parts) : (idx T).map emb = (T : Finset α) := by
    have hslot (j : Fin (T : Finset α).card) :
        emb (σ.shuffleOfIncreasingOrder.slotEquiv ⟨T, j⟩) = (orders T j).1 := by
      change (o (o.symm (σ.equivSigmaParts.symm ⟨T, orders T j⟩))).1 = _
      rw [o.apply_symm_apply]
      rfl
    ext x
    simp only [idx, Combinatorics.FamilySlotShuffleTo.blockSlotSet,
      Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [hslot]
      exact (orders T j).2
    · intro hx
      exact ⟨_, ⟨(orders T).symm ⟨x, hx⟩, rfl⟩, by simp [hslot]⟩
  have horder (i j : Fin S.card) : emb j < emb i ↔ j < i := o.lt_iff_lt
  rw [σ.shuffleOfIncreasingOrder.blockInversionCount_eq_sum_blockSlotSet hCD]
  calc
    _ = ∑ x ∈ idx C, ∑ y ∈ idx D,
          if emb y < emb x then 1 else 0 := by
      simp only [idx, horder]
    _ = ∑ x ∈ (idx C).map emb,
          ∑ y ∈ (idx D).map emb, if y < x then 1 else 0 := by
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

end Finpartition
