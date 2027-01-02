import LeanCondensedMatter.Math.Combinatorics.Shuffle.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Binary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

set_option linter.style.header false

/-!
# Orders and shuffles of finite families

A global order determines one order per fiber and a shuffle, including empty fibers.
This decomposition gives the multinomial count and the factorization of order sums.

A shuffle of `k + 1` ordered slot blocks decomposes into a binary shuffle of the head block against
all tail slots, together with a shuffle internal to the tail family. This is the combinatorial
recursion needed for the finite-family ordered-simplex product identity.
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

private noncomputable def localEnumeration {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i) (order : Fin total ≃ α) (i : ι) :=
  increasingEnumeration (hcard i) (fun x : F i => order.symm (ambientEquiv.symm ⟨i, x⟩))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp
      (ambientEquiv.symm.injective (order.symm.injective h))).2)

/-- Extract the order-preserving family shuffle induced by a global order. -/
private noncomputable def familyShuffleOfOrder {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i)
    (order : Fin total ≃ α) :
    ShuffleTo size total where
  toEquiv :=
    (Equiv.sigmaCongrRight fun i => (localEnumeration F size hcard ambientEquiv order i).1).trans
    (ambientEquiv.symm.trans order.symm)
  strictMono := fun i => (localEnumeration F size hcard ambientEquiv order i).2

/-- A global order on a finite family is equivalent to local fiber orders together with an
order-preserving family shuffle. Empty fibers are retained as zero-size shuffle blocks. -/
noncomputable def familyOrderDecompositionEquiv {total : ℕ} (size : ι → ℕ)
    (hcard : ∀ i, Fintype.card (F i) = size i)
    (ambientEquiv : α ≃ Σ i, F i) :
    (Fin total ≃ α) ≃
      FamilyOrders F size × ShuffleTo size total where
  toFun order :=
    ((fun i => (localEnumeration F size hcard ambientEquiv order i).1),
      familyShuffleOfOrder F size hcard ambientEquiv order)
  invFun x := assembleFamilyOrder F size ambientEquiv x.1 x.2
  left_inv order := by
    ext j
    simp [assembleFamilyOrder, familyShuffleOfOrder]
  right_inv x := by
    obtain ⟨orders, shuffle⟩ := x
    let order := assembleFamilyOrder F size ambientEquiv orders shuffle
    let localEnum := localEnumeration F size hcard ambientEquiv order
    have horders : (fun i => (localEnum i).1) = orders := by
      funext i
      let f := fun j => order.symm (ambientEquiv.symm ⟨i, (localEnum i).1 j⟩)
      have hf : (fun j => shuffle.toEquiv ⟨i, j⟩) = f := by
        apply shuffle.toEquiv_eq_of_strictMono_of_owner i rfl f (localEnum i).2
        intro j
        obtain ⟨k, hk⟩ := (orders i).surjective ((localEnum i).1 j)
        unfold f order
        rw [← hk, assembleFamilyOrder_symm_apply, ShuffleTo.owner_toEquiv]
      apply Equiv.ext
      intro j
      have h := congrFun hf j
      change shuffle.toEquiv ⟨i, j⟩ = order.symm (ambientEquiv.symm ⟨i, (localEnum i).1 j⟩) at h
      rw [← assembleFamilyOrder_symm_apply F size ambientEquiv orders shuffle i j] at h
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        (ambientEquiv.symm.injective (order.symm.injective h.symm))).2
    apply Prod.ext horders
    apply ShuffleTo.ext
    change
      (Equiv.sigmaCongrRight (fun i => (localEnum i).1)).trans
          (ambientEquiv.symm.trans order.symm) = shuffle.toEquiv
    rw [horders]
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact assembleFamilyOrder_symm_apply F size ambientEquiv orders shuffle i j

end FiniteFibers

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

variable {k : ℕ}

/-- Separate the head local-slot fiber from the sigma type of tail fibers. -/
private def Shuffle.headTailLocalSlotEquiv (size : Fin (k + 1) → ℕ) :
    (Σ i : Fin (k + 1), Fin (size i)) ≃
      Fin (size 0) ⊕ (Σ i : Fin k, Fin (size i.succ)) where
  toFun x := Fin.cases (fun j => Sum.inl j) (fun i j => Sum.inr ⟨i, j⟩) x.1 x.2
  invFun
    | Sum.inl j => ⟨0, j⟩
    | Sum.inr x => ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨i, j⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv := by
    rintro (j | ⟨i, j⟩) <;> rfl

/-- Combine a head-versus-tail binary shuffle with an internal tail-family shuffle. -/
noncomputable def Shuffle.cons (size : Fin (k + 1) → ℕ)
    (outer : Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0))
    (tail : Shuffle (Fin.tail size)) :
    Shuffle size where
  toEquiv :=
    (Shuffle.headTailLocalSlotEquiv size).trans
      ((Equiv.sumCongr (Equiv.refl _) tail.toEquiv).trans
        ((BinaryShuffle.sumEquiv outer).trans
          (finCongr (Fin.sum_univ_succ size).symm)))
  strictMono := by
    intro i
    refine Fin.cases ?_ (fun r => ?_) i
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp
        (BinaryShuffle.strictMono_inl outer)
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp
        ((BinaryShuffle.strictMono_inr outer).comp (tail.strictMono r))

/-- Shuffles of `k + 1` blocks are equivalent to a head-versus-tail binary shuffle and a tail-family
shuffle. -/
noncomputable def Shuffle.consEquiv (size : Fin (k + 1) → ℕ) :
    Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0) ×
        Shuffle (Fin.tail size) ≃
      Shuffle size := by
  refine Equiv.ofBijective (fun p => Shuffle.cons size p.1 p.2) ?_
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨outer, tail⟩ ⟨outer', tail'⟩ h
    change Shuffle.cons size outer tail = Shuffle.cons size outer' tail' at h
    have ho : outer = outer' := by
      apply BinaryShuffle.ext_inl
      intro i
      exact (finCongr (Fin.sum_univ_succ size).symm).injective
        (congrArg (fun s : Shuffle size => s.toEquiv ⟨0, i⟩) h)
    subst outer'
    refine Prod.ext rfl ?_
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact Sum.inr.inj ((BinaryShuffle.sumEquiv outer).injective
      ((finCongr (Fin.sum_univ_succ size).symm).injective
        (congrArg (fun s : Shuffle size => s.toEquiv ⟨i.succ, j⟩) h)))
  · rw [Fintype.card_prod, BinaryShuffle.card_eq_choose]
    have hp : (∏ i, (size i).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    apply mul_right_cancel₀ hp
    refine Eq.trans ?_ (ShuffleTo.card_mul_prod_factorial (size := size) rfl).symm
    let n := ∑ i : Fin k, size i.succ
    have ht : Fintype.card (Shuffle (Fin.tail size)) *
        (∏ i : Fin k, (size i.succ).factorial) = n.factorial :=
      ShuffleTo.card_mul_prod_factorial (size := Fin.tail size) rfl
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ size, mul_assoc, mul_left_comm
      (Fintype.card (Shuffle (Fin.tail size))), ht, ← mul_assoc]
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (size 0) n)

end Combinatorics
