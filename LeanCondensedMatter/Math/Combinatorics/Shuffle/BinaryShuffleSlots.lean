import LeanCondensedMatter.Math.Combinatorics.Shuffle.BinaryShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Tuple

set_option linter.style.header false

/-!
# Recursive binary shuffles and ambient slot shuffles

A `BinaryShuffle m n` records only the recursive left/right choices. The tagged-slot equivalence
`Fin m ⊕ Fin n ≃ Fin (m + n)` is constructed recursively by adjoining the new head to the old
slots. Its two restrictions are strictly increasing; disjointness follows from the equivalence.

Injectivity of the recursive presentation and the independent cardinality of ambient left-slot
sets complete the equivalence with `SlotShuffle m n`. Finite sums transport along that equivalence.
-/

open scoped BigOperators

namespace Combinatorics
namespace BinaryShuffle

/-- Split off the new left head, retaining the old tagged slots as the optional tail. -/
private def leftStep (m n : ℕ) : Fin (m + 1) ⊕ Fin n ≃ Option (Fin m ⊕ Fin n) where
  toFun
    | .inl i => Fin.cases none (fun j => some (.inl j)) i
    | .inr j => some (.inr j)
  invFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr j) => .inr j
  left_inv := by
    rintro (i | j)
    · cases i using Fin.cases <;> rfl
    · rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some x => cases x <;> rfl

/-- The tagged local slots are equivalent to all ambient slots. -/
def slotEquiv : ∀ {m n : ℕ}, BinaryShuffle m n → Fin m ⊕ Fin n ≃ Fin (m + n)
  | 0, 0, .nil => finSumFinEquiv
  | m + 1, n, .consLeft σ =>
      (leftStep m n).trans
        ((Equiv.optionCongr (slotEquiv σ)).trans
          ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))
  | m, n + 1, .consRight σ =>
      ((Equiv.sumComm (Fin m) (Fin (n + 1))).trans (leftStep n m)).trans
        ((Equiv.optionCongr ((Equiv.sumComm (Fin n) (Fin m)).trans (slotEquiv σ))).trans
          ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

/-- Ambient position of a left local slot. -/
abbrev leftSlot {m n : ℕ} (σ : BinaryShuffle m n) (i : Fin m) : Fin (m + n) :=
  slotEquiv σ (.inl i)

/-- Ambient position of a right local slot. -/
abbrev rightSlot {m n : ℕ} (σ : BinaryShuffle m n) (j : Fin n) : Fin (m + n) :=
  slotEquiv σ (.inr j)

@[simp]
theorem leftSlot_consLeft_zero {m n : ℕ} (σ : BinaryShuffle m n) :
    slotEquiv (.consLeft σ) (.inl 0) = 0 := by
  simp [slotEquiv, leftStep]

@[simp]
theorem leftSlot_consLeft_succ {m n : ℕ} (σ : BinaryShuffle m n) (i : Fin m) :
    slotEquiv (.consLeft σ) (.inl i.succ) = Fin.cast (by lia) (leftSlot σ i).succ := by
  simp [slotEquiv, leftStep]

@[simp]
theorem rightSlot_consLeft {m n : ℕ} (σ : BinaryShuffle m n) (j : Fin n) :
    slotEquiv (.consLeft σ) (.inr j) = Fin.cast (by lia) (rightSlot σ j).succ := by
  simp [slotEquiv, leftStep]

@[simp]
theorem leftSlot_consRight {m n : ℕ} (σ : BinaryShuffle m n) (i : Fin m) :
    slotEquiv (.consRight σ) (.inl i) = Fin.cast (by lia) (leftSlot σ i).succ := by
  simp [slotEquiv, leftStep]

@[simp]
theorem rightSlot_consRight_zero {m n : ℕ} (σ : BinaryShuffle m n) :
    slotEquiv (.consRight σ) (.inr 0) = 0 := by
  simp [slotEquiv, leftStep]

@[simp]
theorem rightSlot_consRight_succ {m n : ℕ} (σ : BinaryShuffle m n) (j : Fin n) :
    slotEquiv (.consRight σ) (.inr j.succ) = Fin.cast (by lia) (rightSlot σ j).succ := by
  simp [slotEquiv, leftStep]

/-- Left local slots retain their internal order in ambient coordinates. -/
theorem leftSlot_strictMono : ∀ {m n : ℕ} (σ : BinaryShuffle m n), StrictMono (leftSlot σ)
  | 0, 0, .nil => fun i => Fin.elim0 i
  | m + 1, n, .consLeft σ => by
      rw [← Fin.cons_self_tail (leftSlot (.consLeft σ)), Fin.strictMono_cons]
      constructor
      · intro j
        simp only [Fin.tail, leftSlot_consLeft_zero, leftSlot_consLeft_succ]
        change 0 < (leftSlot σ j).val + 1
        lia
      · intro i j hij
        have h := leftSlot_strictMono σ hij
        simp only [Fin.tail, leftSlot_consLeft_succ]
        change (leftSlot σ i).val + 1 < (leftSlot σ j).val + 1
        lia
  | m, n + 1, .consRight σ => by
      intro i j hij
      have h := leftSlot_strictMono σ hij
      simp only [leftSlot_consRight]
      change (leftSlot σ i).val + 1 < (leftSlot σ j).val + 1
      lia

/-- Right local slots retain their internal order in ambient coordinates. -/
theorem rightSlot_strictMono : ∀ {m n : ℕ} (σ : BinaryShuffle m n), StrictMono (rightSlot σ)
  | 0, 0, .nil => fun i => Fin.elim0 i
  | m + 1, n, .consLeft σ => by
      intro i j hij
      have h := rightSlot_strictMono σ hij
      simp only [rightSlot_consLeft]
      change (rightSlot σ i).val + 1 < (rightSlot σ j).val + 1
      lia
  | m, n + 1, .consRight σ => by
      rw [← Fin.cons_self_tail (rightSlot (.consRight σ)), Fin.strictMono_cons]
      constructor
      · intro j
        simp only [Fin.tail, rightSlot_consRight_zero, rightSlot_consRight_succ]
        change 0 < (rightSlot σ j).val + 1
        lia
      · intro i j hij
        have h := rightSlot_strictMono σ hij
        simp only [Fin.tail, rightSlot_consRight_succ]
        change (rightSlot σ i).val + 1 < (rightSlot σ j).val + 1
        lia

/-- Forget the recursive presentation and retain only the ambient slot equivalence. -/
def toSlotShuffle {m n : ℕ} (σ : BinaryShuffle m n) : SlotShuffle m n where
  slotEquiv := slotEquiv σ
  strictMonoLeft := leftSlot_strictMono σ
  strictMonoRight := rightSlot_strictMono σ

/-- The ambient slot equivalence determines the recursive binary shuffle. -/
theorem slotEquiv_injective :
    ∀ {m n : ℕ} (σ τ : BinaryShuffle m n), slotEquiv σ = slotEquiv τ → σ = τ
  | 0, 0, .nil, .nil, _ => rfl
  | m + 1, n, .consLeft σ, .consLeft τ, h => by
      congr 1
      apply slotEquiv_injective σ τ
      apply Equiv.ext
      intro x
      cases x with
      | inl i =>
          apply Fin.ext
          change (leftSlot σ i).val = (leftSlot τ i).val
          have hxv : (leftSlot (.consLeft σ) i.succ).val = (leftSlot (.consLeft τ) i.succ).val :=
            congrArg (fun e => (e (Sum.inl i.succ)).val) h
          simp only [leftSlot_consLeft_succ, Fin.val_cast, Fin.val_succ] at hxv
          lia
      | inr j =>
          apply Fin.ext
          change (rightSlot σ j).val = (rightSlot τ j).val
          have hxv : (rightSlot (.consLeft σ) j).val = (rightSlot (.consLeft τ) j).val :=
            congrArg (fun e => (e (Sum.inr j)).val) h
          simp only [rightSlot_consLeft, Fin.val_cast, Fin.val_succ] at hxv
          lia
  | m + 1, n + 1, .consLeft σ, .consRight τ, h => by
      exfalso
      have hxv : (leftSlot (.consLeft σ) 0).val = (leftSlot (.consRight τ) 0).val :=
        congrArg (fun e => (e (Sum.inl (0 : Fin (m + 1)))).val) h
      simp only [leftSlot_consLeft_zero, leftSlot_consRight, Fin.val_zero,
        Fin.val_cast, Fin.val_succ] at hxv
      lia
  | m, n + 1, .consRight σ, .consRight τ, h => by
      congr 1
      apply slotEquiv_injective σ τ
      apply Equiv.ext
      intro x
      cases x with
      | inl i =>
          apply Fin.ext
          change (leftSlot σ i).val = (leftSlot τ i).val
          have hxv : (leftSlot (.consRight σ) i).val = (leftSlot (.consRight τ) i).val :=
            congrArg (fun e => (e (Sum.inl i)).val) h
          simp only [leftSlot_consRight, Fin.val_cast, Fin.val_succ] at hxv
          lia
      | inr j =>
          apply Fin.ext
          change (rightSlot σ j).val = (rightSlot τ j).val
          have hxv : (rightSlot (.consRight σ) j.succ).val = (rightSlot (.consRight τ) j.succ).val :=
            congrArg (fun e => (e (Sum.inr j.succ)).val) h
          simp only [rightSlot_consRight_succ, Fin.val_cast, Fin.val_succ] at hxv
          lia
  | m + 1, n + 1, .consRight σ, .consLeft τ, h => by
      exfalso
      have hxv : (leftSlot (.consRight σ) 0).val = (leftSlot (.consLeft τ) 0).val :=
        congrArg (fun e => (e (Sum.inl (0 : Fin (m + 1)))).val) h
      simp only [leftSlot_consRight, leftSlot_consLeft_zero, Fin.val_zero,
        Fin.val_cast, Fin.val_succ] at hxv
      lia

/-- Recursive binary shuffles are counted by the same binomial coefficient. -/
theorem card_eq_choose : ∀ (m n : ℕ),
    Fintype.card (BinaryShuffle m n) = Nat.choose (m + n) m
  | 0, n => by simp
  | m + 1, 0 => by simp
  | m + 1, n + 1 => by
      rw [card_succ_succ, card_eq_choose m (n + 1), card_eq_choose (m + 1) n]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (m + n + 1) m).symm

/-- Recursive binary shuffles are equivalent to order-preserving ambient slot shuffles. -/
noncomputable def slotShuffleEquiv (m n : ℕ) :
    BinaryShuffle m n ≃ SlotShuffle m n :=
  Equiv.ofBijective (fun σ : BinaryShuffle m n => toSlotShuffle σ)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun σ τ h => slotEquiv_injective σ τ (congrArg SlotShuffle.slotEquiv h),
        by rw [card_eq_choose, SlotShuffle.card_eq_choose]⟩)

/-- Reindex a finite sum over ambient slot shuffles by recursive binary shuffles. -/
theorem sum_slotShuffle [AddCommMonoid M] (m n : ℕ) (F : SlotShuffle m n → M) :
    ∑ shuffle : SlotShuffle m n, F shuffle =
      ∑ σ : BinaryShuffle m n, F (toSlotShuffle σ) := by
  exact (Equiv.sum_comp (slotShuffleEquiv m n) F).symm

end BinaryShuffle
end Combinatorics
