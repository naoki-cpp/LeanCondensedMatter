import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Tuple

set_option linter.style.header false

/-!
# Order-preserving ambient slot shuffles

A `SlotShuffle m n` interleaves two ordered slot families through an ambient equivalence. Its
left slots determine it uniquely: increasing enumeration of a left-slot set and its complement
constructs the inverse correspondence directly, independently of any recursive shuffle presentation.
-/

namespace Combinatorics

open scoped BigOperators

/-- An order-preserving equivalence of two local slot families with the ambient slots. -/
structure SlotShuffle (m n : ℕ) where
  /-- Equivalence between tagged local slots and ambient slots. -/
  slotEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)
  strictMonoLeft : StrictMono (fun i => slotEquiv (Sum.inl i))
  strictMonoRight : StrictMono (fun j => slotEquiv (Sum.inr j))

/-- Two ambient slot shuffles are equal when their slot equivalences are equal. -/
@[ext]
theorem SlotShuffle.ext {m n : ℕ} {σ τ : SlotShuffle m n}
    (h : σ.slotEquiv = τ.slotEquiv) : σ = τ := by
  cases σ
  cases τ
  cases h
  rfl

/-- Ambient slot shuffles form a finite type. -/
noncomputable instance SlotShuffle.instFintype (m n : ℕ) : Fintype (SlotShuffle m n) :=
  Fintype.ofInjective (fun σ : SlotShuffle m n => σ.slotEquiv)
    (fun _ _ h => SlotShuffle.ext h)

/-- Ambient positions occupied by the left local slots. -/
abbrev SlotShuffle.leftSlots {m n : ℕ} (σ : SlotShuffle m n) : Finset (Fin (m + n)) :=
  SumEquiv.leftImage σ.slotEquiv

/-- The increasing enumeration of the left slots is the left shuffle slot map. -/
theorem SlotShuffle.leftSlots_orderEmbOfFin {m n : ℕ}
    (σ : SlotShuffle m n) (i : Fin m) :
    σ.leftSlots.orderEmbOfFin (show σ.leftSlots.card = m by simp) i =
      σ.slotEquiv (Sum.inl i) := by
  have h := Finset.orderEmbOfFin_unique
    (s := σ.leftSlots) (h := (show σ.leftSlots.card = m by simp))
    (f := fun q => σ.slotEquiv (Sum.inl q))
    (fun q => (SumEquiv.mem_leftImage_iff σ.slotEquiv _).2 ⟨q, rfl⟩)
    σ.strictMonoLeft
  exact congrFun h.symm i

/-- The complement of the left slots has the right perturbation order. -/
@[simp]
theorem SlotShuffle.card_sdiff_leftSlots {m n : ℕ} (σ : SlotShuffle m n) :
    ((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots).card = n := by
  simp [Finset.card_sdiff]

/-- The increasing enumeration of the complement of the left slots is the right slot map. -/
theorem SlotShuffle.sdiffLeftSlots_orderEmbOfFin {m n : ℕ}
    (σ : SlotShuffle m n) (j : Fin n) :
    ((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots).orderEmbOfFin
        σ.card_sdiff_leftSlots j =
      σ.slotEquiv (Sum.inr j) := by
  have h := Finset.orderEmbOfFin_unique
    (s := (Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots)
    (h := σ.card_sdiff_leftSlots)
    (f := fun q => σ.slotEquiv (Sum.inr q))
    (fun q => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact (SumEquiv.mem_rightImage_iff_not_mem_leftImage σ.slotEquiv _).1
        ((SumEquiv.mem_rightImage_iff σ.slotEquiv _).2 ⟨q, rfl⟩))
    σ.strictMonoRight
  exact congrFun h.symm j

/-- The local right slots identified with the ambient complement of the left slots in increasing
order. -/
noncomputable def SlotShuffle.sdiffLeftSlotsOrderEquiv {m n : ℕ}
    (σ : SlotShuffle m n) :
    Fin n ≃ ↥((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots) :=
  (((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots).orderIsoOfFin
    σ.card_sdiff_leftSlots).toEquiv

/-- A slot shuffle is uniquely determined by the ambient positions of its left slots. -/
theorem SlotShuffle.eq_of_leftSlots_eq {m n : ℕ} {σ τ : SlotShuffle m n}
    (hslots : σ.leftSlots = τ.leftSlots) : σ = τ := by
  apply SlotShuffle.ext
  apply Equiv.ext
  intro x
  cases x with
  | inl i =>
      exact congrFun (σ.strictMonoLeft.eq_of_fin_range_subset τ.strictMonoLeft
        (fun k => (SumEquiv.mem_leftImage_iff σ.slotEquiv _).1 (by
          rw [show SumEquiv.leftImage σ.slotEquiv = SumEquiv.leftImage τ.slotEquiv from hslots]
          exact (SumEquiv.mem_leftImage_iff τ.slotEquiv _).2 ⟨k, rfl⟩))) i
  | inr j =>
      exact congrFun (σ.strictMonoRight.eq_of_fin_range_subset τ.strictMonoRight
        (fun k => (SumEquiv.mem_rightImage_iff σ.slotEquiv _).1 (by
          rw [SumEquiv.mem_rightImage_iff_not_mem_leftImage,
            show SumEquiv.leftImage σ.slotEquiv = SumEquiv.leftImage τ.slotEquiv from hslots,
            ← SumEquiv.mem_rightImage_iff_not_mem_leftImage τ.slotEquiv]
          exact (SumEquiv.mem_rightImage_iff τ.slotEquiv _).2 ⟨k, rfl⟩))) j

/-- Record only the ambient set occupied by the left family. -/
def SlotShuffle.toLeftSlotSet {m n : ℕ} (σ : SlotShuffle m n) : Set.powersetCard (Fin (m + n)) m :=
  ⟨σ.leftSlots, by simp⟩

private theorem card_leftSlotSet_complement {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    ((Finset.univ : Finset (Fin (m + n))) \ s.1).card = n := by
  simp [Finset.card_sdiff]

/-- Enumerate a left-slot set and its complement increasingly. -/
private noncomputable def SlotShuffle.ofLeftSlotSet {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    SlotShuffle m n where
  slotEquiv :=
    (Equiv.sumCongr (s.1.orderIsoOfFin s.2).toEquiv
      (((Finset.univ : Finset (Fin (m + n))) \ s.1).orderIsoOfFin
        (card_leftSlotSet_complement s)).toEquiv).trans
      ((subsetSumSdiffEquiv (Finset.subset_univ s.1)).trans
        (Equiv.subtypeUnivEquiv (fun x : Fin (m + n) => Finset.mem_univ x)))
  strictMonoLeft := by
    intro i j hij
    exact (s.1.orderIsoOfFin s.2).strictMono hij
  strictMonoRight := by
    intro i j hij
    exact (((Finset.univ : Finset (Fin (m + n))) \ s.1).orderIsoOfFin
      (card_leftSlotSet_complement s)).strictMono hij

private theorem SlotShuffle.ofLeftSlotSet_leftSlots {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    (SlotShuffle.ofLeftSlotSet s).leftSlots = s.1 := by
  ext x
  change x ∈ SumEquiv.leftImage (SlotShuffle.ofLeftSlotSet s).slotEquiv ↔ x ∈ s.1
  rw [SumEquiv.mem_leftImage_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.1.orderIsoOfFin s.2 i).2
  · intro hx
    refine ⟨(s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩, ?_⟩
    change ((s.1.orderIsoOfFin s.2 ((s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩) : ↥s.1) :
      Fin (m + n)) = x
    simp

/-- Ambient slot shuffles are equivalent to their ambient left-slot sets. -/
noncomputable def slotShuffleLeftSlotSetEquiv (m n : ℕ) :
    SlotShuffle m n ≃ Set.powersetCard (Fin (m + n)) m where
  toFun := SlotShuffle.toLeftSlotSet
  invFun := SlotShuffle.ofLeftSlotSet
  left_inv σ := SlotShuffle.eq_of_leftSlots_eq (SlotShuffle.ofLeftSlotSet_leftSlots σ.toLeftSlotSet)
  right_inv s := Subtype.ext (SlotShuffle.ofLeftSlotSet_leftSlots s)

/-- Ambient slot shuffles have the binomial cardinality of their left-slot sets. -/
theorem SlotShuffle.card_eq_choose (m n : ℕ) :
    Fintype.card (SlotShuffle m n) = Nat.choose (m + n) m := by
  rw [Fintype.card_congr (slotShuffleLeftSlotSetEquiv m n)]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    (Set.powersetCard.card (α := Fin (m + n)) (n := m))

/-- Reindex a finite sum over left-slot sets by ambient slot shuffles. -/
theorem sum_leftSlotSet [AddCommMonoid M] (m n : ℕ) (F : Set.powersetCard (Fin (m + n)) m → M) :
    ∑ s : Set.powersetCard (Fin (m + n)) m, F s =
      ∑ σ : SlotShuffle m n, F σ.toLeftSlotSet := by
  exact (Equiv.sum_comp (slotShuffleLeftSlotSetEquiv m n) F).symm

namespace SlotShuffle

/-- Split off the new left head, retaining the old tagged slots as the optional tail. -/
private def leftStep (m n : ℕ) : Fin (m + 1) ⊕ Fin n ≃ Option (Fin m ⊕ Fin n) :=
  (Equiv.sumCongr ((finSuccEquiv m).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin m)))
    (Equiv.refl (Fin n))).trans
    ((Equiv.sumAssoc (Fin m) (PUnit : Type) (Fin n)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sumComm (PUnit : Type) (Fin n))).trans
        ((Equiv.sumAssoc (Fin m) (Fin n) (PUnit : Type)).symm.trans
          (Equiv.optionEquivSumPUnit.{0, 0} (Fin m ⊕ Fin n)).symm)))

private def leftEquiv {m n : ℕ} (σ : SlotShuffle m n) :
    Fin (m + 1) ⊕ Fin n ≃ Fin (m + 1 + n) :=
  (leftStep m n).trans
    ((Equiv.optionCongr σ.slotEquiv).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

private def rightEquiv {m n : ℕ} (σ : SlotShuffle m n) :
    Fin m ⊕ Fin (n + 1) ≃ Fin (m + (n + 1)) :=
  ((Equiv.sumComm (Fin m) (Fin (n + 1))).trans (leftStep n m)).trans
    ((Equiv.optionCongr ((Equiv.sumComm (Fin n) (Fin m)).trans σ.slotEquiv)).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

@[simp]
private theorem leftSlot_leftEquiv_zero {m n : ℕ} (σ : SlotShuffle m n) :
    leftEquiv σ (.inl 0) = 0 := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
private theorem leftSlot_leftEquiv_succ {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    leftEquiv σ (.inl i.succ) = Fin.cast (by lia) (σ.slotEquiv (.inl i)).succ := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
private theorem rightSlot_leftEquiv {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    leftEquiv σ (.inr j) = Fin.cast (by lia) (σ.slotEquiv (.inr j)).succ := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
private theorem leftSlot_rightEquiv {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    rightEquiv σ (.inl i) = Fin.cast (by lia) (σ.slotEquiv (.inl i)).succ := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
private theorem rightSlot_rightEquiv_zero {m n : ℕ} (σ : SlotShuffle m n) :
    rightEquiv σ (.inr 0) = 0 := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
private theorem rightSlot_rightEquiv_succ {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    rightEquiv σ (.inr j.succ) = Fin.cast (by lia) (σ.slotEquiv (.inr j)).succ := by
  simp [leftEquiv, rightEquiv, leftStep, Equiv.sumCongr_apply]

/-- Adjoin the outermost left slot to an ambient shuffle. -/
def consLeft {m n : ℕ} (σ : SlotShuffle m n) : SlotShuffle (m + 1) n where
  slotEquiv := leftEquiv σ
  strictMonoLeft := by
    change StrictMono (fun i => leftEquiv σ (.inl i))
    rw [← Fin.cons_self_tail (fun i => leftEquiv σ (.inl i)), Fin.strictMono_cons]
    constructor
    · intro j
      simp only [Fin.tail, leftSlot_leftEquiv_zero, leftSlot_leftEquiv_succ]
      change 0 < (σ.slotEquiv (.inl j)).val + 1
      omega
    · intro i j hij
      simp only [Fin.tail, leftSlot_leftEquiv_succ]
      exact Fin.cast_strictMono _ (Fin.strictMono_succ (σ.strictMonoLeft hij))
  strictMonoRight := by
    intro i j hij
    simp only [rightSlot_leftEquiv]
    exact Fin.cast_strictMono _ (Fin.strictMono_succ (σ.strictMonoRight hij))

/-- Adjoin the outermost right slot to an ambient shuffle. -/
def consRight {m n : ℕ} (σ : SlotShuffle m n) : SlotShuffle m (n + 1) where
  slotEquiv := rightEquiv σ
  strictMonoLeft := by
    intro i j hij
    simp only [leftSlot_rightEquiv]
    exact Fin.cast_strictMono _ (Fin.strictMono_succ (σ.strictMonoLeft hij))
  strictMonoRight := by
    change StrictMono (fun j => rightEquiv σ (.inr j))
    rw [← Fin.cons_self_tail (fun j => rightEquiv σ (.inr j)), Fin.strictMono_cons]
    constructor
    · intro j
      simp only [Fin.tail, rightSlot_rightEquiv_zero, rightSlot_rightEquiv_succ]
      change 0 < (σ.slotEquiv (.inr j)).val + 1
      omega
    · intro i j hij
      simp only [Fin.tail, rightSlot_rightEquiv_succ]
      exact Fin.cast_strictMono _ (Fin.strictMono_succ (σ.strictMonoRight hij))

@[simp]
theorem leftSlot_consLeft_zero {m n : ℕ} (σ : SlotShuffle m n) :
    (consLeft σ).slotEquiv (.inl 0) = 0 := by
  exact leftSlot_leftEquiv_zero σ

@[simp]
theorem leftSlot_consLeft_succ {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    (consLeft σ).slotEquiv (.inl i.succ) = Fin.cast (by lia) (σ.slotEquiv (.inl i)).succ := by
  exact leftSlot_leftEquiv_succ σ i

@[simp]
theorem rightSlot_consLeft {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    (consLeft σ).slotEquiv (.inr j) = Fin.cast (by lia) (σ.slotEquiv (.inr j)).succ := by
  exact rightSlot_leftEquiv σ j

@[simp]
theorem leftSlot_consRight {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    (consRight σ).slotEquiv (.inl i) = Fin.cast (by lia) (σ.slotEquiv (.inl i)).succ := by
  exact leftSlot_rightEquiv σ i

@[simp]
theorem rightSlot_consRight_zero {m n : ℕ} (σ : SlotShuffle m n) :
    (consRight σ).slotEquiv (.inr 0) = 0 := by
  exact rightSlot_rightEquiv_zero σ

@[simp]
theorem rightSlot_consRight_succ {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    (consRight σ).slotEquiv (.inr j.succ) = Fin.cast (by lia) (σ.slotEquiv (.inr j)).succ := by
  exact rightSlot_rightEquiv_succ σ j

private theorem consLeft_injective {m n : ℕ} :
    Function.Injective (consLeft (m := m) (n := n)) := by
  intro σ τ h
  apply SlotShuffle.ext
  apply Equiv.ext
  intro x
  cases x with
  | inl i =>
      have hv := congrArg (fun s : SlotShuffle (m + 1) n =>
        (s.slotEquiv (.inl i.succ)).val) h
      simp only [leftSlot_consLeft_succ, Fin.val_cast, Fin.val_succ] at hv
      exact Fin.ext (Nat.add_right_cancel hv)
  | inr j =>
      have hv := congrArg (fun s : SlotShuffle (m + 1) n =>
        (s.slotEquiv (.inr j)).val) h
      simp only [rightSlot_consLeft, Fin.val_cast, Fin.val_succ] at hv
      exact Fin.ext (Nat.add_right_cancel hv)

private theorem consRight_injective {m n : ℕ} :
    Function.Injective (consRight (m := m) (n := n)) := by
  intro σ τ h
  apply SlotShuffle.ext
  apply Equiv.ext
  intro x
  cases x with
  | inl i =>
      have hv := congrArg (fun s : SlotShuffle m (n + 1) =>
        (s.slotEquiv (.inl i)).val) h
      simp only [leftSlot_consRight, Fin.val_cast, Fin.val_succ] at hv
      exact Fin.ext (Nat.add_right_cancel hv)
  | inr j =>
      have hv := congrArg (fun s : SlotShuffle m (n + 1) =>
        (s.slotEquiv (.inr j.succ)).val) h
      simp only [rightSlot_consRight_succ, Fin.val_cast, Fin.val_succ] at hv
      exact Fin.ext (Nat.add_right_cancel hv)

private theorem consLeft_ne_consRight {m n : ℕ}
    (σ : SlotShuffle m (n + 1)) (τ : SlotShuffle (m + 1) n) :
    consLeft σ ≠ consRight τ := by
  intro h
  have hv := congrArg (fun s : SlotShuffle (m + 1) (n + 1) =>
    (s.slotEquiv (.inl 0)).val) h
  simp only [leftSlot_consLeft_zero, leftSlot_consRight, Fin.val_zero, Fin.val_cast,
    Fin.val_succ] at hv
  omega

/-- A shuffle with both families nonempty is determined by its outermost slot and tail. -/
noncomputable def outerEquiv (m n : ℕ) :
    SlotShuffle m (n + 1) ⊕ SlotShuffle (m + 1) n ≃ SlotShuffle (m + 1) (n + 1) :=
  Equiv.ofBijective (Sum.elim consLeft consRight) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro x y h
      cases x with
      | inl σ =>
          cases y with
          | inl τ => exact congrArg Sum.inl (consLeft_injective h)
          | inr τ => exact False.elim (consLeft_ne_consRight σ τ h)
      | inr σ =>
          cases y with
          | inl τ => exact False.elim (consLeft_ne_consRight τ σ h.symm)
          | inr τ => exact congrArg Sum.inr (consRight_injective h)
    · rw [Fintype.card_sum, card_eq_choose, card_eq_choose, card_eq_choose]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (m + n + 1) m)

/-- Split a shuffle sum by the side supplying the outermost slot. -/
theorem sum_succ_succ [AddCommMonoid M] (m n : ℕ)
    (F : SlotShuffle (m + 1) (n + 1) → M) :
    ∑ σ : SlotShuffle (m + 1) (n + 1), F σ =
      (∑ σ : SlotShuffle m (n + 1), F (consLeft σ)) +
        ∑ σ : SlotShuffle (m + 1) n, F (consRight σ) := by
  simpa [outerEquiv] using (Equiv.sum_comp (outerEquiv m n) F).symm

end SlotShuffle

end Combinatorics
