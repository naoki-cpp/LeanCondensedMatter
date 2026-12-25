import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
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

/-- The two-block case of a family shuffle, with the left block indexed by false. -/
abbrev SlotShuffle (m n : ℕ) :=
  FamilySlotShuffleTo (fun b : Bool => if b then n else m) (m + n)

/-- Read the two blocks as the summands of a disjoint sum. -/
def SlotShuffle.sumEquiv {m n : ℕ} (σ : SlotShuffle m n) : Fin m ⊕ Fin n ≃ Fin (m + n) :=
  (binaryBlockTagEquiv m n).symm.trans σ.slotEquiv

theorem SlotShuffle.sumEquiv_binaryBlockShuffle {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hl : StrictMono (fun i => e (Sum.inl i))) (hr : StrictMono (fun j => e (Sum.inr j))) :
    SlotShuffle.sumEquiv (m := m) (n := n) (binaryBlockShuffle e hl hr) = e := by
  apply Equiv.ext
  intro x
  exact congrArg e ((binaryBlockTagEquiv m n).apply_symm_apply x)

theorem SlotShuffle.ext {m n : ℕ} {σ τ : SlotShuffle m n}
    (h : σ.sumEquiv = τ.sumEquiv) : σ = τ := by
  apply FamilySlotShuffleTo.ext
  apply Equiv.ext
  intro x
  obtain ⟨y, rfl⟩ := (binaryBlockTagEquiv m n).symm.surjective x
  exact congrArg (fun e : Fin m ⊕ Fin n ≃ Fin (m + n) => e y) h

theorem SlotShuffle.strictMonoLeft {m n : ℕ} (σ : SlotShuffle m n) :
    StrictMono (fun i => σ.sumEquiv (Sum.inl i)) :=
  σ.strictMono false

theorem SlotShuffle.strictMonoRight {m n : ℕ} (σ : SlotShuffle m n) :
    StrictMono (fun j => σ.sumEquiv (Sum.inr j)) :=
  σ.strictMono true

/-- Ambient positions occupied by the left local slots. -/
abbrev SlotShuffle.leftSlots {m n : ℕ} (σ : SlotShuffle m n) : Finset (Fin (m + n)) :=
  SumEquiv.leftImage σ.sumEquiv

/-- The increasing enumeration of the left slots is the left shuffle slot map. -/
theorem SlotShuffle.leftSlots_orderEmbOfFin {m n : ℕ}
    (σ : SlotShuffle m n) (i : Fin m) :
    σ.leftSlots.orderEmbOfFin (show σ.leftSlots.card = m by simp) i =
      σ.sumEquiv (Sum.inl i) := by
  have h := Finset.orderEmbOfFin_unique
    (s := σ.leftSlots) (h := (show σ.leftSlots.card = m by simp))
    (f := fun q => σ.sumEquiv (Sum.inl q))
    (fun q => (SumEquiv.mem_leftImage_iff σ.sumEquiv _).2 ⟨q, rfl⟩)
    σ.strictMonoLeft
  exact congrFun h.symm i

/-- The complement of the left slots has one position per right slot. -/
@[simp]
theorem SlotShuffle.card_sdiff_leftSlots {m n : ℕ} (σ : SlotShuffle m n) :
    ((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots).card = n := by
  simp [Finset.card_sdiff]

/-- The increasing enumeration of the complement of the left slots is the right slot map. -/
theorem SlotShuffle.sdiffLeftSlots_orderEmbOfFin {m n : ℕ}
    (σ : SlotShuffle m n) (j : Fin n) :
    ((Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots).orderEmbOfFin
        σ.card_sdiff_leftSlots j =
      σ.sumEquiv (Sum.inr j) := by
  have h := Finset.orderEmbOfFin_unique
    (s := (Finset.univ : Finset (Fin (m + n))) \ σ.leftSlots)
    (h := σ.card_sdiff_leftSlots)
    (f := fun q => σ.sumEquiv (Sum.inr q))
    (fun q => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact (SumEquiv.mem_rightImage_iff_not_mem_leftImage σ.sumEquiv _).1
        ((SumEquiv.mem_rightImage_iff σ.sumEquiv _).2 ⟨q, rfl⟩))
    σ.strictMonoRight
  exact congrFun h.symm j

/-- A slot shuffle is uniquely determined by the ambient positions of its left slots. -/
theorem SlotShuffle.eq_of_leftSlots_eq {m n : ℕ} {σ τ : SlotShuffle m n}
    (hslots : σ.leftSlots = τ.leftSlots) : σ = τ := by
  apply SlotShuffle.ext
  apply Equiv.ext
  rintro (i | j)
  · rw [← σ.leftSlots_orderEmbOfFin, ← τ.leftSlots_orderEmbOfFin]
    simp only [hslots]
  · rw [← σ.sdiffLeftSlots_orderEmbOfFin, ← τ.sdiffLeftSlots_orderEmbOfFin]
    simp only [hslots]

private theorem card_leftSlotSet_complement {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    ((Finset.univ : Finset (Fin (m + n))) \ s.1).card = n := by
  simp [Finset.card_sdiff]

/-- Enumerate a left-slot set and its complement increasingly. -/
private noncomputable def SlotShuffle.ofLeftSlotSet {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    SlotShuffle m n := by
  refine binaryBlockShuffle ((Equiv.sumCongr (s.1.orderIsoOfFin s.2).toEquiv
      (((Finset.univ : Finset (Fin (m + n))) \ s.1).orderIsoOfFin
        (card_leftSlotSet_complement s)).toEquiv).trans
      ((subsetSumSdiffEquiv (Finset.subset_univ s.1)).trans
        (Equiv.subtypeUnivEquiv (fun x : Fin (m + n) => Finset.mem_univ x)))) ?_ ?_
  · intro i j hij
    exact (s.1.orderIsoOfFin s.2).strictMono hij
  · intro i j hij
    exact (((Finset.univ : Finset (Fin (m + n))) \ s.1).orderIsoOfFin
      (card_leftSlotSet_complement s)).strictMono hij

private theorem SlotShuffle.ofLeftSlotSet_leftSlots {m n : ℕ} (s : Set.powersetCard (Fin (m + n)) m) :
    (SlotShuffle.ofLeftSlotSet s).leftSlots = s.1 := by
  exact Finset.image_orderEmbOfFin_univ s.1 s.2

/-- Ambient slot shuffles are equivalent to their ambient left-slot sets. -/
noncomputable def SlotShuffle.equivPowersetCard (m n : ℕ) :
    SlotShuffle m n ≃ Set.powersetCard (Fin (m + n)) m where
  toFun σ := ⟨σ.leftSlots, by simp⟩
  invFun := SlotShuffle.ofLeftSlotSet
  left_inv σ := SlotShuffle.eq_of_leftSlots_eq (SlotShuffle.ofLeftSlotSet_leftSlots
    (m := m) (n := n) ⟨σ.leftSlots, by simp⟩)
  right_inv s := Subtype.ext (SlotShuffle.ofLeftSlotSet_leftSlots s)

/-- Ambient slot shuffles have the binomial cardinality of their left-slot sets. -/
theorem SlotShuffle.card_eq_choose (m n : ℕ) :
    Fintype.card (SlotShuffle m n) = Nat.choose (m + n) m := by
  rw [Fintype.card_congr (SlotShuffle.equivPowersetCard m n)]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    (Set.powersetCard.card (α := Fin (m + n)) (n := m))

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
    ((Equiv.optionCongr σ.sumEquiv).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

private def rightEquiv {m n : ℕ} (σ : SlotShuffle m n) :
    Fin m ⊕ Fin (n + 1) ≃ Fin (m + (n + 1)) :=
  ((Equiv.sumComm (Fin m) (Fin (n + 1))).trans (leftStep n m)).trans
    ((Equiv.optionCongr ((Equiv.sumComm (Fin n) (Fin m)).trans σ.sumEquiv)).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

/-- Adjoin the outermost left slot to an ambient shuffle. -/
def consLeft {m n : ℕ} (σ : SlotShuffle m n) : SlotShuffle (m + 1) n := by
  refine binaryBlockShuffle (leftEquiv σ) ?_ ?_
  · rw [← Fin.cons_self_tail (fun i => leftEquiv σ (.inl i)), Fin.strictMono_cons]
    constructor
    · intro j
      simp [Fin.tail, leftEquiv, leftStep, Equiv.sumCongr_apply, Fin.lt_def]
    · intro i j hij
      simpa [Fin.tail, leftEquiv, leftStep, Equiv.sumCongr_apply] using σ.strictMonoLeft hij
  · intro i j hij
    simpa [leftEquiv, leftStep, Equiv.sumCongr_apply] using σ.strictMonoRight hij

/-- Adjoin the outermost right slot to an ambient shuffle. -/
def consRight {m n : ℕ} (σ : SlotShuffle m n) : SlotShuffle m (n + 1) := by
  refine binaryBlockShuffle (rightEquiv σ) ?_ ?_
  · intro i j hij
    simpa [rightEquiv, leftStep, Equiv.sumCongr_apply] using σ.strictMonoLeft hij
  · rw [← Fin.cons_self_tail (fun j => rightEquiv σ (.inr j)), Fin.strictMono_cons]
    constructor
    · intro j
      simp [Fin.tail, rightEquiv, leftStep, Equiv.sumCongr_apply]
    · intro i j hij
      simpa [Fin.tail, rightEquiv, leftStep, Equiv.sumCongr_apply] using σ.strictMonoRight hij

@[simp]
theorem consLeft_slotEquiv_inl_zero {m n : ℕ} (σ : SlotShuffle m n) :
    (consLeft σ).sumEquiv (.inl 0) = 0 := by
  rw [consLeft, sumEquiv_binaryBlockShuffle]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consLeft_slotEquiv_inl_succ {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    (consLeft σ).sumEquiv (.inl i.succ) = Fin.cast (by lia) (σ.sumEquiv (.inl i)).succ := by
  rw [consLeft, sumEquiv_binaryBlockShuffle]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consLeft_slotEquiv_inr {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    (consLeft σ).sumEquiv (.inr j) = Fin.cast (by lia) (σ.sumEquiv (.inr j)).succ := by
  rw [consLeft, sumEquiv_binaryBlockShuffle]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_slotEquiv_inl {m n : ℕ} (σ : SlotShuffle m n) (i : Fin m) :
    (consRight σ).sumEquiv (.inl i) = Fin.cast (by lia) (σ.sumEquiv (.inl i)).succ := by
  rw [consRight, sumEquiv_binaryBlockShuffle]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_slotEquiv_inr_zero {m n : ℕ} (σ : SlotShuffle m n) :
    (consRight σ).sumEquiv (.inr 0) = 0 := by
  rw [consRight, sumEquiv_binaryBlockShuffle]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_slotEquiv_inr_succ {m n : ℕ} (σ : SlotShuffle m n) (j : Fin n) :
    (consRight σ).sumEquiv (.inr j.succ) = Fin.cast (by lia) (σ.sumEquiv (.inr j)).succ := by
  rw [consRight, sumEquiv_binaryBlockShuffle]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

/-- A shuffle with both families nonempty is determined by its outermost slot and tail. -/
noncomputable def outerEquiv (m n : ℕ) :
    SlotShuffle m (n + 1) ⊕ SlotShuffle (m + 1) n ≃ SlotShuffle (m + 1) (n + 1) :=
  Equiv.ofBijective (Sum.elim consLeft consRight) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
      · intro σ τ h
        apply SlotShuffle.ext
        apply Equiv.ext
        rintro (i | j)
        · simpa using congrArg (fun s : SlotShuffle (m + 1) (n + 1) => s.sumEquiv (.inl i.succ)) h
        · simpa using congrArg (fun s : SlotShuffle (m + 1) (n + 1) => s.sumEquiv (.inr j)) h
      · intro σ τ h
        apply SlotShuffle.ext
        apply Equiv.ext
        rintro (i | j)
        · simpa using congrArg (fun s : SlotShuffle (m + 1) (n + 1) => s.sumEquiv (.inl i)) h
        · simpa using congrArg (fun s : SlotShuffle (m + 1) (n + 1) => s.sumEquiv (.inr j.succ)) h
      · intro σ τ h
        have hzero := congrArg (fun s : SlotShuffle (m + 1) (n + 1) => (s.sumEquiv (.inl 0)).val) h
        simp at hzero
    · rw [Fintype.card_sum, card_eq_choose, card_eq_choose, card_eq_choose]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (m + n + 1) m).symm

/-- Split a shuffle sum by the side supplying the outermost slot. -/
theorem sum_succ_succ [AddCommMonoid M] (m n : ℕ)
    (F : SlotShuffle (m + 1) (n + 1) → M) :
    ∑ σ : SlotShuffle (m + 1) (n + 1), F σ =
      (∑ σ : SlotShuffle m (n + 1), F (consLeft σ)) +
        ∑ σ : SlotShuffle (m + 1) n, F (consRight σ) := by
  simpa [outerEquiv] using (Equiv.sum_comp (outerEquiv m n) F).symm

end SlotShuffle

end Combinatorics
