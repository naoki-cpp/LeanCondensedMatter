import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.header false

/-!
# Orders decomposed by finite families

A global order on a finite type that is presented as a disjoint union of finite fibers decomposes
canonically into one local order per fiber together with an order-preserving family shuffle.

Unlike a `Finpartition`, the family index is retained even when a fiber is empty. This is needed
for component decompositions in which some components contribute no slots of the selected sector.
-/

namespace Combinatorics

variable {ι α : Type*}
variable (F : ι → Type*)

/-- One order for every fiber when the block size is supplied explicitly. -/
abbrev FamilyOrders (F : ι → Type*) (size : ι → ℕ) :=
  ∀ i, Fin (size i) ≃ F i

/-- Assemble a global order with an explicitly indexed family of block sizes. -/
def assembleFamilyOrder {total : ℕ} (size : ι → ℕ)
    (ambientEquiv : α ≃ Σ i, F i)
    (orders : FamilyOrders F size)
    (shuffle : FamilySlotShuffleTo size total) :
    Fin total ≃ α :=
  shuffle.slotEquiv.symm.trans ((Equiv.sigmaCongrRight orders).trans ambientEquiv.symm)

@[simp]
theorem assembleFamilyOrder_symm_apply {total : ℕ} (size : ι → ℕ)
    (ambientEquiv : α ≃ Σ i, F i)
    (orders : FamilyOrders F size)
    (shuffle : FamilySlotShuffleTo size total)
    (i : ι) (j : Fin (size i)) :
    (assembleFamilyOrder F size ambientEquiv orders shuffle).symm
        (ambientEquiv.symm ⟨i, orders i j⟩) = shuffle.slotEquiv ⟨i, j⟩ := by
  simp only [assembleFamilyOrder, Equiv.symm_trans, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
  exact (Equiv.sigmaCongrRight orders).symm_apply_apply ⟨i, j⟩

/-- Changing the ambient shuffle while retaining the same family of
local orders is exactly precomposition of the original global order by
the inverse ambient slot relabeling. This is the algebraic identification
between owner-shuffle transport and component interaction-order shuffles. -/
theorem assembleFamilyOrder_ambientRelabel {total : ℕ}
    (size : ι → ℕ) (ambientEquiv : α ≃ Σ i, F i)
    (orders : FamilyOrders F size)
    (σ τ : FamilySlotShuffleTo size total) :
    (σ.ambientRelabel τ).symm.trans
        (assembleFamilyOrder F size ambientEquiv orders σ) =
      assembleFamilyOrder F size ambientEquiv orders τ := by
  ext v
  simp [assembleFamilyOrder, FamilySlotShuffleTo.ambientRelabel]

private theorem familyGlobalSlot_injective {total : ℕ}
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) (i : ι) :
    Function.Injective (fun x : F i => order.symm (ambientEquiv.symm ⟨i, x⟩)) := by
  intro x y h
  have h₁ := order.symm.injective h
  have h₂ := ambientEquiv.symm.injective h₁
  exact eq_of_heq (Sigma.mk.inj_iff.mp h₂).2

/-- Reassembling a family order places the prescribed block-local
vertex at exactly its shuffled global slot. Unlike the inverse
decomposition theorem, this requires no finiteness assumptions on
either the family index or the ambient vertex type. -/
theorem assembleFamilyOrder_apply_slot {total : ℕ} (size : ι → ℕ)
    (ambientEquiv : α ≃ Σ i, F i)
    (orders : FamilyOrders F size)
    (shuffle : FamilySlotShuffleTo size total)
    (i : ι) (j : Fin (size i)) :
    (assembleFamilyOrder F size ambientEquiv orders shuffle)
        (shuffle.slotEquiv ⟨i, j⟩) =
      ambientEquiv.symm ⟨i, orders i j⟩ := by
  rw [← Equiv.eq_symm_apply, assembleFamilyOrder_symm_apply]

section FiniteFibers

variable [∀ i, Fintype (F i)]

/-- Local orders induced by increasing ambient position in each fiber. -/
noncomputable def inducedFamilyOrders {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) : FamilyOrders F size := fun i =>
  letI := LinearOrder.lift' (fun x : F i => order.symm (ambientEquiv.symm ⟨i, x⟩))
    (familyGlobalSlot_injective F ambientEquiv order i)
  (Fintype.orderIsoFinOfCardEq (F i) (hcard i)).toEquiv

/-- The extracted local order of each fiber is strictly increasing in ambient slot number. -/
theorem strictMono_inducedFamilyOrders {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) (i : ι) :
    StrictMono (fun j => order.symm
      (ambientEquiv.symm ⟨i, inducedFamilyOrders F size hcard ambientEquiv order i j⟩)) := by
  letI := LinearOrder.lift' (fun x : F i => order.symm (ambientEquiv.symm ⟨i, x⟩))
    (familyGlobalSlot_injective F ambientEquiv order i)
  exact (Fintype.orderIsoFinOfCardEq (F i) (hcard i)).strictMono

/-- Extract the order-preserving family shuffle induced by a global order. -/
private noncomputable def familyShuffleOfOrder {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) :
    FamilySlotShuffleTo size total where
  slotEquiv :=
    (Equiv.sigmaCongrRight (inducedFamilyOrders F size hcard ambientEquiv order)).trans
    (ambientEquiv.symm.trans order.symm)
  strictMono := strictMono_inducedFamilyOrders F size hcard ambientEquiv order

/-- Uniqueness of an increasing local fiber order under an ambient
global order. -/
theorem familyOrder_eq_of_strictMono {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) (i : ι)
    (localOrder : Fin (size i) ≃ F i)
    (hlocal : StrictMono
      (fun j => order.symm (ambientEquiv.symm ⟨i, localOrder j⟩))) :
    localOrder = inducedFamilyOrders F size hcard ambientEquiv order i := by
  apply Equiv.ext
  intro j
  apply familyGlobalSlot_injective F ambientEquiv order i
  have hcanonical : StrictMono (fun k => order.symm
      (ambientEquiv.symm ⟨i, inducedFamilyOrders F size hcard ambientEquiv order i k⟩)) :=
    strictMono_inducedFamilyOrders F size hcard ambientEquiv order i
  refine congrFun (hlocal.eq_of_fin_range_subset hcanonical ?_) j
  intro k
  obtain ⟨q, hq⟩ := localOrder.surjective
    (inducedFamilyOrders F size hcard ambientEquiv order i k)
  exact ⟨q, congrArg (fun x : F i => order.symm (ambientEquiv.symm ⟨i, x⟩)) hq⟩

/-- A global order on a finite family is equivalent to local fiber orders together with an
order-preserving family shuffle. Empty fibers are retained as zero-size shuffle blocks. -/
noncomputable def familyOrderDecompositionEquiv {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i) :
    (Fin total ≃ α) ≃
      FamilyOrders F size × FamilySlotShuffleTo size total where
  toFun order :=
    (inducedFamilyOrders F size hcard ambientEquiv order,
      familyShuffleOfOrder F size hcard ambientEquiv order)
  invFun x := assembleFamilyOrder F size ambientEquiv x.1 x.2
  left_inv order := by
    ext j
    simp [assembleFamilyOrder, familyShuffleOfOrder]
  right_inv x := by
    obtain ⟨orders, shuffle⟩ := x
    let order := assembleFamilyOrder F size ambientEquiv orders shuffle
    have horders :
        inducedFamilyOrders F size hcard ambientEquiv order = orders := by
      funext i
      symm
      apply familyOrder_eq_of_strictMono F size hcard ambientEquiv order i (orders i)
      intro a b hab
      simp only [order, assembleFamilyOrder_symm_apply]
      exact shuffle.strictMono i hab
    apply Prod.ext horders
    apply FamilySlotShuffleTo.ext
    change
      (Equiv.sigmaCongrRight (inducedFamilyOrders F size hcard ambientEquiv order)).trans
          (ambientEquiv.symm.trans order.symm) = shuffle.slotEquiv
    rw [horders]
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact assembleFamilyOrder_symm_apply F size ambientEquiv orders shuffle i j

/-- The inverse shuffle of a decomposed global order recovers the
family index of the vertex occupying each ambient slot. -/
theorem owner_familyOrderDecompositionEquiv {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) (v : Fin total) :
    (familyOrderDecompositionEquiv F size hcard ambientEquiv order).2.owner v =
      (ambientEquiv (order v)).1 := by
  rfl

end FiniteFibers

/-- An increasing enumeration of the prescribed size is the canonical local
shuffle embedding as soon as every enumerated slot belongs to that owner. -/
theorem FamilySlotShuffleTo.slotEquiv_eq_of_strictMono_of_owner
    {ι : Type*} {size : ι → ℕ} {total n : ℕ}
    (σ : FamilySlotShuffleTo size total) (i : ι) (hsize : size i = n)
    (f : Fin n → Fin total) (hf : StrictMono f)
    (howner : ∀ j, σ.owner (f j) = i) :
    (fun j => σ.slotEquiv ⟨i, (finCongr hsize).symm j⟩) = f := by
  subst n
  change (fun j => σ.slotEquiv ⟨i, j⟩) = f
  apply StrictMono.eq_of_fin_range_subset (σ.strictMono i) hf
  intro j
  let v : {v : Fin total // σ.owner v = i} := ⟨f j, howner j⟩
  exact ⟨σ.ownerFiberEquiv i v, congrArg Subtype.val ((σ.ownerFiberEquiv i).symm_apply_apply v)⟩

open Classical in
/-- Construct the unique order-preserving shuffle of a fixed prescribed
local size from an owner assignment with those fiber cardinalities. -/
noncomputable def FamilySlotShuffleTo.ofOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (owner : Fin total → ι)
    (hcard : ∀ i, Fintype.card {v : Fin total // owner v = i} = size i) :
    FamilySlotShuffleTo size total where
  slotEquiv := (Equiv.sigmaCongrRight fun i =>
    (Fintype.orderIsoFinOfCardEq {v : Fin total // owner v = i} (hcard i)).toEquiv).trans
      (Equiv.sigmaFiberEquiv owner)
  strictMono i := fun _ _ h =>
    (Fintype.orderIsoFinOfCardEq {v : Fin total // owner v = i} (hcard i)).strictMono h

open Classical in
/-- At fixed block sizes, assignments of all ambient slots to named
blocks, each with exactly its prescribed size, are equivalent to
order-preserving family shuffles. This includes empty blocks. -/
noncomputable def FamilySlotShuffleTo.equivOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ} :
    FamilySlotShuffleTo size total ≃
      {owner : Fin total → ι //
        ∀ i, Fintype.card {v : Fin total // owner v = i} = size i} where
  toFun σ :=
    ⟨σ.owner, fun i => σ.card_ownerFiber i⟩
  invFun o := FamilySlotShuffleTo.ofOwner o.1 o.2
  left_inv σ := by
    let τ := FamilySlotShuffleTo.ofOwner σ.owner
      (fun i => σ.card_ownerFiber i)
    change τ = σ
    apply FamilySlotShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact congrFun (τ.slotEquiv_eq_of_strictMono_of_owner i rfl _ (σ.strictMono i)
      (fun k => σ.owner_slotEquiv ⟨i, k⟩)) j
  right_inv _ := Subtype.ext rfl

open Classical in
/-- Any assignment of a finite sequence of slots to named blocks is uniquely
encoded by its realized fiber sizes and their increasing interleaving shuffle.
The equivalence also retains blocks whose fiber has size zero. -/
noncomputable def ownerSizeShuffleEquiv
    {ι : Type*} {total : ℕ} :
    (Fin total → ι) ≃
      Σ size : ι → ℕ, FamilySlotShuffleTo size total := by
  classical
  let sizes (owner : Fin total → ι) (i : ι) :=
    Fintype.card {v : Fin total // owner v = i}
  refine (Equiv.sigmaFiberEquiv sizes).symm.trans (Equiv.sigmaCongrRight fun size => ?_)
  refine (Equiv.subtypeEquivRight ?_).trans
    (FamilySlotShuffleTo.equivOwner (size := size) (total := total)).symm
  intro owner
  exact funext_iff

/-- A family shuffle exists exactly when its local sizes sum to the ambient size. -/
theorem FamilySlotShuffleTo.nonempty_iff_sum
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {n : ℕ} :
    Nonempty (FamilySlotShuffleTo size n) ↔ ∑ i : ι, size i = n := by
  classical
  constructor
  · rintro ⟨σ⟩
    simpa [Fintype.card_sigma] using (Fintype.card_congr σ.slotEquiv)
  · intro hsum
    have hc : Fintype.card (Fin n) = Fintype.card (Σ i, Fin (size i)) := by
      simpa [Fintype.card_sigma] using hsum.symm
    exact ⟨(familyOrderDecompositionEquiv (fun i => Fin (size i)) size
      (fun i => Fintype.card_fin _) (Equiv.refl _) (Fintype.equivOfCardEq hc)).2⟩

/-- Sum over all orders of an arbitrary finite family by first summing over
interleavings, then over the individual fiber orders. Empty fibers are retained,
so the ordered support need not contain every vertex of a diagram. -/
theorem sum_order_eq_mul_prod_sum_familyOrders
    {ι α R : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [CommSemiring R]
    (F : ι → Type*) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i) {total : ℕ}
    (e : α ≃ Σ i, F i)
    (globalWeight : (Fin total ≃ α) → R)
    (localWeight : ∀ i, (Fin (size i) ≃ F i) → R) (c : R)
    (hshuffle : ∀ orders : FamilyOrders F size,
      (∑ shuffle : FamilySlotShuffleTo size total,
        globalWeight (assembleFamilyOrder F size e orders shuffle)) =
        c * ∏ i, localWeight i (orders i)) :
    (∑ order : Fin total ≃ α, globalWeight order) =
      c * ∏ i, ∑ order : Fin (size i) ≃ F i, localWeight i order := by
  classical
  calc
    _ = ∑ x : FamilyOrders F size × FamilySlotShuffleTo size total,
        globalWeight (assembleFamilyOrder F size e x.1 x.2) := by
      rw [← Equiv.sum_comp (familyOrderDecompositionEquiv F size hcard e).symm]
      rfl
    _ = ∑ orders : FamilyOrders F size,
        c * ∏ i, localWeight i (orders i) := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro orders
      exact hshuffle orders
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using (Finset.prod_univ_sum
        (fun i => (Finset.univ : Finset (Fin (size i) ≃ F i))) localWeight).symm

end Combinatorics
