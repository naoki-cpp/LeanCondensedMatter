import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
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

open Combinatorics in
private def assemblePairing (π : Finpartition s)
    (P : ∀ B : π.parts, PairingOn ↥B.1) : PairingOn ↥s :=
  (PairingOn.sigmaCongrRight P).transport π.equivSigmaParts

open Combinatorics in
private theorem assemblePairing_partner (π : Finpartition s)
    (P : ∀ B : π.parts, PairingOn ↥B.1) (B : π.parts) (x : ↥B.1) :
    (assemblePairing π P).partner (π.equivSigmaParts.symm ⟨B, x⟩) =
      π.equivSigmaParts.symm ⟨B, (P B).partner x⟩ := by
  simp only [assemblePairing, PairingOn.transport_partner, Equiv.apply_symm_apply,
    PairingOn.sigmaCongrRight_partner]

open Combinatorics in
private theorem pow_crossingCount_assemblePairing [LinearOrder α]
    {R : Type*} [CommMonoid R] (ζ : R) (hζ : ζ ^ 2 = 1)
    (π : Finpartition s) (F : ∀ B : π.parts, PairingOn ↥B.1) :
    ζ ^ (assemblePairing π F).crossingCount =
      ζ ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts) *
        ∏ B, ζ ^ (F B).crossingCount := by
  classical
  let P := assemblePairing π F
  let e := π.equivSigmaParts.symm
  have hp := assemblePairing_partner π F
  have hm (B : π.parts) : StrictMono (fun x : ↥B.1 => e ⟨B, x⟩) :=
    fun _ _ h => h
  let pe := P.normalizedPairSigmaEquiv F e hp
  have he := P.normalizedPairSigmaEquiv_apply_of_strictMono F e hp hm
  let order := Fintype.equivFin π.parts
  have hi := P.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
    pe (fun B => (F B).pairEndpointEquiv) (fun B x => e ⟨B, x⟩)
    (fun B p => Or.inl (by simpa only [PairingOn.pairEndpointEquiv_apply,
      pairEndpointAt_zero, pairEndpointAt_one] using he B p)) order order.injective
  have hsum : (∑ BC ∈ (Finset.univ : Finset π.parts).offDiag,
      if order BC.1 < order BC.2 then
        ∑ x : ↥BC.1.1, ∑ y : ↥BC.2.1, if e ⟨BC.2, y⟩ < e ⟨BC.1, x⟩ then 1 else 0
      else 0) = π.shuffleOfIncreasingOrder.orderedBlockInversionCount order := by
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.sum_congr rfl
    intro BC hBC
    by_cases h : order BC.1 < order BC.2
    · rw [ite_eq_left h, ite_eq_left h, shuffleOfIncreasingOrder_blockInversionCount
        s π BC.1 BC.2 (Finset.mem_offDiag.mp hBC).2.2]
      change (∑ x : ↥BC.1.1, ∑ y : ↥BC.2.1, if y.1 < x.1 then (1 : ℕ) else 0) = _
      rw [← Finset.sum_coe_sort BC.1.1
        (fun x => ∑ y ∈ BC.2.1, if y < x then (1 : ℕ) else 0)]
      exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_coe_sort BC.2.1 (fun y => if y < x.1 then (1 : ℕ) else 0)
    · simp [h]
  rw [hsum] at hi
  change ζ ^ P.crossingCount = _
  rw [P.crossingCount_eq_sum_localCrossingCount_add_inter F pe
    (fun B x => e ⟨B, x⟩) hm he, pow_add, pow_eq_pow_of_modEq (n := 2) hi hζ,
    ← Finset.prod_pow_eq_pow_sum, mul_comm]

open Combinatorics in
private theorem assemblePairing_bind (σ : Finpartition s)
    (Q : ∀ B : σ.parts, Finpartition B.1)
    (F : ∀ C : (σ.bind fun B hB => Q ⟨B, hB⟩).parts, PairingOn ↥C.1) :
    assemblePairing (σ.bind fun B hB => Q ⟨B, hB⟩) F =
      assemblePairing σ (fun B => assemblePairing (Q B) (fun C =>
        F ⟨C.1, Finpartition.mem_bind.mpr ⟨B.1, B.2, C.2⟩⟩)) := by
  classical
  let π := σ.bind fun B hB => Q ⟨B, hB⟩
  let localPair (B : σ.parts) (C : (Q B).parts) : PairingOn ↥C.1 :=
    F ⟨C.1, Finpartition.mem_bind.mpr ⟨B.1, B.2, C.2⟩⟩
  apply PairingOn.ext
  apply Equiv.ext
  intro x
  obtain ⟨B, hB, hxB⟩ := σ.exists_mem x.2
  let b : σ.parts := ⟨B, hB⟩
  obtain ⟨C, hC, hxC⟩ := (Q b).exists_mem hxB
  let c : (Q b).parts := ⟨C, hC⟩
  let d : π.parts := ⟨C, Finpartition.mem_bind.mpr ⟨B, hB, hC⟩⟩
  let y : ↥C := ⟨x.1, hxC⟩
  have h₁ := congrArg Subtype.val (assemblePairing_partner π F d y)
  have h₂ := congrArg Subtype.val
    (assemblePairing_partner σ (fun B => assemblePairing (Q B) (localPair B)) b ⟨x.1, hxB⟩)
  have h₃ := congrArg Subtype.val (assemblePairing_partner (Q b) (localPair b) c y)
  apply Subtype.ext
  exact h₁.trans (h₂.trans h₃).symm

open Combinatorics in
/-- The exchange weight of an even-block refinement factors into its coarse
shuffle and the local shuffles. Crossing parity of a compatible perfect
pairing gives the same exchange weight, independently of the chosen pairing. -/
theorem pow_orderedBlockInversionCount_bind [LinearOrder α]
    {R : Type*} [CommGroupWithZero R] (ζ : R) (hζ : ζ ^ 2 = 1) (hζ0 : ζ ≠ 0)
    (σ : Finpartition s) (Q : ∀ B : σ.parts, Finpartition B.1)
    (heven : ∀ C : (σ.bind fun B hB => Q ⟨B, hB⟩).parts, Even C.1.card) :
    let π := σ.bind fun B hB => Q ⟨B, hB⟩
    ζ ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts) =
      ζ ^ σ.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin σ.parts) *
        ∏ B : σ.parts, ζ ^ (Q B).shuffleOfIncreasingOrder.orderedBlockInversionCount
          (Fintype.equivFin (Q B).parts) := by
  classical
  let π := σ.bind fun B hB => Q ⟨B, hB⟩
  let P (C : Finset α) (h : Even C.card) : PairingOn ↥C :=
    (PairingOn.sumSwap (Fin (C.card / 2))).transport
      (C.equivFin.trans ((finCongr (by
        have hh := Nat.two_mul_div_two_of_even h
        omega)).trans finSumFinEquiv.symm))
  let F (C : π.parts) : PairingOn ↥C.1 := P C.1 (heven C)
  let localPair (B : σ.parts) (C : (Q B).parts) : PairingOn ↥C.1 :=
    F ⟨C.1, Finpartition.mem_bind.mpr ⟨B.1, B.2, C.2⟩⟩
  let w (C : Finset α) : R := if h : Even C.card then ζ ^ (P C h).crossingCount else 1
  have hw (C : π.parts) : ζ ^ (F C).crossingCount = w C.1 := by
    simp [w, F, heven C]
  have hproducts :
      (∏ C : π.parts, ζ ^ (F C).crossingCount) =
        ∏ B : σ.parts, ∏ C : (Q B).parts, ζ ^ (localPair B C).crossingCount := by
    simp_rw [localPair, hw]
    change (∏ C : π.parts, w C.1) = ∏ B : σ.parts, ∏ C : (Q B).parts, w C.1
    simp_rw [Finset.prod_coe_sort]
    change partitionProduct w π = _
    rw [partitionProduct_bind, ← Finset.univ_eq_attach]
    rfl
  have h := (pow_crossingCount_assemblePairing ζ hζ π F).symm.trans
    ((congrArg (fun P : PairingOn ↥s => ζ ^ P.crossingCount)
      (assemblePairing_bind σ Q F)).trans
      (pow_crossingCount_assemblePairing ζ hζ σ
        (fun B => assemblePairing (Q B) (localPair B))))
  have hlocal (B : σ.parts) := pow_crossingCount_assemblePairing ζ hζ (Q B) (localPair B)
  simp_rw [hlocal, Finset.prod_mul_distrib] at h
  rw [hproducts, ← mul_assoc] at h
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun B _ =>
    Finset.prod_ne_zero_iff.mpr fun C _ => pow_ne_zero _ hζ0) h

end Finpartition
