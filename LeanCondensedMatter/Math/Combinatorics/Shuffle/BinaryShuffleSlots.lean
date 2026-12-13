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
private def leftStep (m n : ℕ) : Fin (m + 1) ⊕ Fin n ≃ Option (Fin m ⊕ Fin n) :=
  (Equiv.sumCongr ((finSuccEquiv m).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin m)))
    (Equiv.refl (Fin n))).trans
    ((Equiv.sumAssoc (Fin m) (PUnit : Type) (Fin n)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sumComm (PUnit : Type) (Fin n))).trans
        ((Equiv.sumAssoc (Fin m) (Fin n) (PUnit : Type)).symm.trans
          (Equiv.optionEquivSumPUnit.{0, 0} (Fin m ⊕ Fin n)).symm)))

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
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem leftSlot_consLeft_succ {m n : ℕ} (σ : BinaryShuffle m n) (i : Fin m) :
    slotEquiv (.consLeft σ) (.inl i.succ) = Fin.cast (by lia) (leftSlot σ i).succ := by
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem rightSlot_consLeft {m n : ℕ} (σ : BinaryShuffle m n) (j : Fin n) :
    slotEquiv (.consLeft σ) (.inr j) = Fin.cast (by lia) (rightSlot σ j).succ := by
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem leftSlot_consRight {m n : ℕ} (σ : BinaryShuffle m n) (i : Fin m) :
    slotEquiv (.consRight σ) (.inl i) = Fin.cast (by lia) (leftSlot σ i).succ := by
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem rightSlot_consRight_zero {m n : ℕ} (σ : BinaryShuffle m n) :
    slotEquiv (.consRight σ) (.inr 0) = 0 := by
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem rightSlot_consRight_succ {m n : ℕ} (σ : BinaryShuffle m n) (j : Fin n) :
    slotEquiv (.consRight σ) (.inr j.succ) = Fin.cast (by lia) (rightSlot σ j).succ := by
  simp [slotEquiv, leftStep, Equiv.sumCongr_apply]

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
        simp only [Fin.tail, leftSlot_consLeft_succ]
        exact Fin.cast_strictMono _ (Fin.strictMono_succ (leftSlot_strictMono σ hij))
  | m, n + 1, .consRight σ => by
      intro i j hij
      simp only [leftSlot_consRight]
      exact Fin.cast_strictMono _ (Fin.strictMono_succ (leftSlot_strictMono σ hij))

/-- Right local slots retain their internal order in ambient coordinates. -/
theorem rightSlot_strictMono : ∀ {m n : ℕ} (σ : BinaryShuffle m n), StrictMono (rightSlot σ)
  | 0, 0, .nil => fun i => Fin.elim0 i
  | m + 1, n, .consLeft σ => by
      intro i j hij
      simp only [rightSlot_consLeft]
      exact Fin.cast_strictMono _ (Fin.strictMono_succ (rightSlot_strictMono σ hij))
  | m, n + 1, .consRight σ => by
      rw [← Fin.cons_self_tail (rightSlot (.consRight σ)), Fin.strictMono_cons]
      constructor
      · intro j
        simp only [Fin.tail, rightSlot_consRight_zero, rightSlot_consRight_succ]
        change 0 < (rightSlot σ j).val + 1
        lia
      · intro i j hij
        simp only [Fin.tail, rightSlot_consRight_succ]
        exact Fin.cast_strictMono _ (Fin.strictMono_succ (rightSlot_strictMono σ hij))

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
      apply Equiv.optionCongr_injective
      apply ((leftStep m n).symm.equivCongr
        ((finSuccEquiv (m + n)).symm.trans
          (finCongr (show (m + n) + 1 = m + 1 + n by omega)))).injective
      simpa only [slotEquiv, Equiv.equivCongr, Equiv.coe_fn_mk, Equiv.symm_symm,
        Equiv.trans_assoc] using h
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
      apply ((Equiv.sumComm (Fin m) (Fin n)).equivCongr (Equiv.refl (Fin (m + n)))).injective
      apply Equiv.optionCongr_injective
      apply (((Equiv.sumComm (Fin m) (Fin (n + 1))).trans (leftStep n m)).symm.equivCongr
        ((finSuccEquiv (m + n)).symm.trans
          (finCongr (show (m + n) + 1 = m + (n + 1) by omega)))).injective
      simpa only [slotEquiv, Equiv.equivCongr, Equiv.coe_fn_mk, Equiv.symm_symm,
        Equiv.sumComm_symm, Equiv.trans_refl, Equiv.trans_assoc] using h
  | m + 1, n + 1, .consRight σ, .consLeft τ, h => by
      exfalso
      have hxv : (leftSlot (.consRight σ) 0).val = (leftSlot (.consLeft τ) 0).val :=
        congrArg (fun e => (e (Sum.inl (0 : Fin (m + 1)))).val) h
      simp only [leftSlot_consRight, leftSlot_consLeft_zero, Fin.val_zero,
        Fin.val_cast, Fin.val_succ] at hxv
      lia

/-- Binary shuffles form a finite type by their injective ambient slot presentation. -/
noncomputable instance instFintype (m n : ℕ) : Fintype (BinaryShuffle m n) :=
  Fintype.ofInjective (fun σ : BinaryShuffle m n => slotEquiv σ)
    (fun σ τ h => slotEquiv_injective σ τ h)

@[simp]
theorem card_zero_left (n : ℕ) : Fintype.card (BinaryShuffle 0 n) = 1 := by
  rw [Fintype.card_congr (zeroLeftEquiv n)]
  simp

@[simp]
theorem card_zero_right (m : ℕ) : Fintype.card (BinaryShuffle m 0) = 1 := by
  rw [Fintype.card_congr (zeroRightEquiv m)]
  simp

/-- Pascal recursion for the number of binary shuffles. -/
theorem card_succ_succ (m n : ℕ) :
    Fintype.card (BinaryShuffle (m + 1) (n + 1)) =
      Fintype.card (BinaryShuffle m (n + 1)) +
        Fintype.card (BinaryShuffle (m + 1) n) := by
  rw [Fintype.card_congr (outerEquiv m n)]
  simp

/-- A finite sum over shuffles with no left slots has one term. -/
theorem sum_zero_left [AddCommMonoid M] (n : ℕ) (F : BinaryShuffle 0 n → M) :
    ∑ σ : BinaryShuffle 0 n, F σ = F (allRight n) := by
  simpa [zeroLeftEquiv, one_nsmul] using (Equiv.sum_comp (zeroLeftEquiv n).symm F).symm

/-- A finite sum over shuffles with no right slots has one term. -/
theorem sum_zero_right [AddCommMonoid M] (m : ℕ) (F : BinaryShuffle m 0 → M) :
    ∑ σ : BinaryShuffle m 0, F σ = F (allLeft m) := by
  simpa [zeroRightEquiv, one_nsmul] using (Equiv.sum_comp (zeroRightEquiv m).symm F).symm

/-- Split a finite shuffle sum by the side that supplies the outermost slot. -/
theorem sum_succ_succ [AddCommMonoid M] (m n : ℕ)
    (F : BinaryShuffle (m + 1) (n + 1) → M) :
    ∑ σ : BinaryShuffle (m + 1) (n + 1), F σ =
      (∑ σ : BinaryShuffle m (n + 1), F (.consLeft σ)) +
        ∑ σ : BinaryShuffle (m + 1) n, F (.consRight σ) := by
  simpa [outerEquiv] using (Equiv.sum_comp (outerEquiv m n).symm F).symm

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
