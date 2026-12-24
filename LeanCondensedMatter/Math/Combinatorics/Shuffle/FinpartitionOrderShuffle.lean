import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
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

end Finpartition
