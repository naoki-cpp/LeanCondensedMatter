import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Basic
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
    (shuffle : ShuffleTo size total) :
    Fin total ≃ α :=
  shuffle.toEquiv.symm.trans ((Equiv.sigmaCongrRight orders).trans ambientEquiv.symm)

@[simp]
theorem assembleFamilyOrder_symm_apply {total : ℕ} (size : ι → ℕ)
    (ambientEquiv : α ≃ Σ i, F i)
    (orders : FamilyOrders F size)
    (shuffle : ShuffleTo size total)
    (i : ι) (j : Fin (size i)) :
    (assembleFamilyOrder F size ambientEquiv orders shuffle).symm
        (ambientEquiv.symm ⟨i, orders i j⟩) = shuffle.toEquiv ⟨i, j⟩ := by
  simp only [assembleFamilyOrder, Equiv.symm_trans, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
  exact (Equiv.sigmaCongrRight orders).symm_apply_apply ⟨i, j⟩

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
    (shuffle : ShuffleTo size total)
    (i : ι) (j : Fin (size i)) :
    (assembleFamilyOrder F size ambientEquiv orders shuffle)
        (shuffle.toEquiv ⟨i, j⟩) =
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
    ShuffleTo size total where
  toEquiv :=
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
      FamilyOrders F size × ShuffleTo size total where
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
    apply ShuffleTo.ext
    change
      (Equiv.sigmaCongrRight (inducedFamilyOrders F size hcard ambientEquiv order)).trans
          (ambientEquiv.symm.trans order.symm) = shuffle.toEquiv
    rw [horders]
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact assembleFamilyOrder_symm_apply F size ambientEquiv orders shuffle i j

end FiniteFibers

/-- In increasing ambient coordinates, each block enumerates its image in order. -/
theorem ShuffleTo.orderEmbOfFin_apply [LinearOrder α] {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (i : ι) {f : Fin total → α} (hf : StrictMono f)
    {s : Finset α} (hc : s.card = size i) (hm : ∀ j, f (σ.toEquiv ⟨i, j⟩) ∈ s)
    (j : Fin (size i)) : f (σ.toEquiv ⟨i, j⟩) = s.orderEmbOfFin hc j :=
  congrFun (Finset.orderEmbOfFin_unique hc (f := fun k => f (σ.toEquiv ⟨i, k⟩)) hm
    (hf.comp (σ.strictMono i))) j

/-- An increasing enumeration of the prescribed size is the canonical local
shuffle embedding as soon as every enumerated slot belongs to that owner. -/
theorem ShuffleTo.toEquiv_eq_of_strictMono_of_owner
    {ι : Type*} {size : ι → ℕ} {total n : ℕ}
    (σ : ShuffleTo size total) (i : ι) (hsize : size i = n)
    (f : Fin n → Fin total) (hf : StrictMono f)
    (howner : ∀ j, σ.owner (f j) = i) :
    (fun j => σ.toEquiv ⟨i, (finCongr hsize).symm j⟩) = f := by
  subst n
  change (fun j => σ.toEquiv ⟨i, j⟩) = f
  apply StrictMono.eq_of_fin_range_subset (σ.strictMono i) hf
  intro j
  let v : {v : Fin total // σ.owner v = i} := ⟨f j, howner j⟩
  exact ⟨σ.ownerFiberEquiv i v, congrArg Subtype.val ((σ.ownerFiberEquiv i).symm_apply_apply v)⟩

open Classical in
/-- Construct the unique order-preserving shuffle of a fixed prescribed
local size from an owner assignment with those fiber cardinalities. -/
noncomputable def ShuffleTo.ofOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (owner : Fin total → ι)
    (hcard : ∀ i, Fintype.card {v : Fin total // owner v = i} = size i) :
    ShuffleTo size total where
  toEquiv := (Equiv.sigmaCongrRight fun i =>
    (Fintype.orderIsoFinOfCardEq {v : Fin total // owner v = i} (hcard i)).toEquiv).trans
      (Equiv.sigmaFiberEquiv owner)
  strictMono i := fun _ _ h =>
    (Fintype.orderIsoFinOfCardEq {v : Fin total // owner v = i} (hcard i)).strictMono h

open Classical in
/-- At fixed block sizes, assignments of all ambient slots to named
blocks, each with exactly its prescribed size, are equivalent to
order-preserving family shuffles. This includes empty blocks. -/
noncomputable def ShuffleTo.equivOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ} :
    ShuffleTo size total ≃
      {owner : Fin total → ι //
        ∀ i, Fintype.card {v : Fin total // owner v = i} = size i} where
  toFun σ :=
    ⟨σ.owner, fun i => σ.card_ownerFiber i⟩
  invFun o := ShuffleTo.ofOwner o.1 o.2
  left_inv σ := by
    let τ := ShuffleTo.ofOwner σ.owner
      (fun i => σ.card_ownerFiber i)
    change τ = σ
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact congrFun (τ.toEquiv_eq_of_strictMono_of_owner i rfl _ (σ.strictMono i)
      (fun k => σ.owner_toEquiv ⟨i, k⟩)) j
  right_inv _ := Subtype.ext rfl

open Classical in
/-- Any assignment of a finite sequence of slots to named blocks is uniquely
encoded by its realized fiber sizes and their increasing interleaving shuffle.
The equivalence also retains blocks whose fiber has size zero. -/
noncomputable def ownerSizeShuffleEquiv
    {ι : Type*} {total : ℕ} :
    (Fin total → ι) ≃
      Σ size : ι → ℕ, ShuffleTo size total := by
  classical
  let sizes (owner : Fin total → ι) (i : ι) :=
    Fintype.card {v : Fin total // owner v = i}
  refine (Equiv.sigmaFiberEquiv sizes).symm.trans (Equiv.sigmaCongrRight fun size => ?_)
  refine (Equiv.subtypeEquivRight ?_).trans
    (ShuffleTo.equivOwner (size := size) (total := total)).symm
  intro owner
  exact funext_iff

/-- A family shuffle exists exactly when its local sizes sum to the ambient size. -/
theorem ShuffleTo.nonempty_iff_sum
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {n : ℕ} :
    Nonempty (ShuffleTo size n) ↔ ∑ i : ι, size i = n := by
  classical
  constructor
  · rintro ⟨σ⟩
    simpa [Fintype.card_sigma] using (Fintype.card_congr σ.toEquiv)
  · intro hsum
    have hc : Fintype.card (Fin n) = Fintype.card (Σ i, Fin (size i)) := by
      simpa [Fintype.card_sigma] using hsum.symm
    exact ⟨(familyOrderDecompositionEquiv (fun i => Fin (size i)) size
      (fun i => Fintype.card_fin _) (Equiv.refl _) (Fintype.equivOfCardEq hc)).2⟩

/-- The multinomial count of shuffles, including families with empty blocks. -/
theorem ShuffleTo.card_mul_prod_factorial
    {ι : Type*} [Fintype ι] {size : ι → ℕ} {n : ℕ} (hsum : ∑ i, size i = n) :
    Fintype.card (ShuffleTo size n) * ∏ i, (size i).factorial = n.factorial := by
  classical
  obtain ⟨σ⟩ := ShuffleTo.nonempty_iff_sum.mpr hsum
  rw [mul_comm]
  simpa only [FamilyOrders, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm,
    Fintype.card_fin] using (Fintype.card_congr (familyOrderDecompositionEquiv (total := n)
      (fun i => Fin (size i)) size (fun _ => Fintype.card_fin _) σ.toEquiv.symm)).symm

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
      (∑ shuffle : ShuffleTo size total,
        globalWeight (assembleFamilyOrder F size e orders shuffle)) =
        c * ∏ i, localWeight i (orders i)) :
    (∑ order : Fin total ≃ α, globalWeight order) =
      c * ∏ i, ∑ order : Fin (size i) ≃ F i, localWeight i order := by
  classical
  calc
    _ = ∑ x : FamilyOrders F size × ShuffleTo size total,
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
