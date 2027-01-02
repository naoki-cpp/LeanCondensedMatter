import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Tuple

set_option linter.style.header false

/-!
# Binary shuffles

A choice of m positions among m + n determines the two increasing enumerations.
The first position belongs to exactly one of the two blocks.
-/

namespace Combinatorics.BinaryShuffle

open scoped BigOperators

noncomputable section

variable {m n : ℕ}

theorem card_sdiff (s : Set.powersetCard (Fin (m + n)) m) :
    (Finset.univ \ s.val).card = n := by
  have hs : s.val.card = m := s.property
  simp [Finset.card_sdiff, hs]

/-- Enumerate the chosen positions and their complement in increasing order. -/
def sumEquiv (s : Set.powersetCard (Fin (m + n)) m) : Fin m ⊕ Fin n ≃ Fin (m + n) :=
  (Equiv.sumCongr (s.val.orderIsoOfFin s.property).toEquiv
    ((Finset.univ \ s.val).orderIsoOfFin (card_sdiff s)).toEquiv).trans
    ((subsetSumSdiffEquiv (Finset.subset_univ s.val)).trans
      ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩)

theorem strictMono_inl (s : Set.powersetCard (Fin (m + n)) m) :
    StrictMono (fun i => sumEquiv s (.inl i)) :=
  (s.val.orderEmbOfFin s.property).strictMono

theorem strictMono_inr (s : Set.powersetCard (Fin (m + n)) m) :
    StrictMono (fun j => sumEquiv s (.inr j)) :=
  ((Finset.univ \ s.val).orderEmbOfFin (card_sdiff s)).strictMono

theorem ext_inl {s t : Set.powersetCard (Fin (m + n)) m}
    (h : ∀ i, sumEquiv s (.inl i) = sumEquiv t (.inl i)) : s = t := by
  apply Subtype.ext
  have hs : s.val.card = m := s.property
  have ht : t.val.card = m := t.property
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq (ht.trans hs.symm))
  intro x hx
  obtain ⟨i, hi⟩ := (s.val.orderIsoOfFin s.property).surjective ⟨x, hx⟩
  have he : sumEquiv s (.inl i) = x := congrArg Subtype.val hi
  rw [← he, h]
  exact (t.val.orderIsoOfFin t.property i).property

theorem card_eq_choose (m n : ℕ) :
    Fintype.card (Set.powersetCard (Fin (m + n)) m) = Nat.choose (m + n) m := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    (Set.powersetCard.card (α := Fin (m + n)) (n := m))

private def positions (e : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    Set.powersetCard (Fin (m + n)) m :=
  ⟨SumEquiv.leftImage e, by simp⟩

private theorem sumEquiv_positions (e : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hl : StrictMono (fun i => e (.inl i))) (hr : StrictMono (fun j => e (.inr j))) :
    sumEquiv (positions e) = e := by
  apply Equiv.ext
  rintro (i | j)
  · exact (congrFun (Finset.orderEmbOfFin_unique (positions e).property
      (fun q => (SumEquiv.mem_leftImage_iff e _).2 ⟨q, rfl⟩) hl) i).symm
  · refine (congrFun (Finset.orderEmbOfFin_unique (card_sdiff (positions e)) ?_ hr) j).symm
    intro q
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (SumEquiv.mem_rightImage_iff_not_mem_leftImage e _).1
        ((SumEquiv.mem_rightImage_iff e _).2 ⟨q, rfl⟩)⟩

/-- Split off the new left head, retaining the old tagged slots as the optional tail. -/
private def leftStep (m n : ℕ) : Fin (m + 1) ⊕ Fin n ≃ Option (Fin m ⊕ Fin n) :=
  (Equiv.sumCongr ((finSuccEquiv m).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin m)))
    (Equiv.refl (Fin n))).trans
    ((Equiv.sumAssoc (Fin m) (PUnit : Type) (Fin n)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sumComm (PUnit : Type) (Fin n))).trans
        ((Equiv.sumAssoc (Fin m) (Fin n) (PUnit : Type)).symm.trans
          (Equiv.optionEquivSumPUnit.{0, 0} (Fin m ⊕ Fin n)).symm)))

private def leftEquiv (σ : Set.powersetCard (Fin (m + n)) m) :
    Fin (m + 1) ⊕ Fin n ≃ Fin (m + 1 + n) :=
  (leftStep m n).trans
    ((Equiv.optionCongr (sumEquiv σ)).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

private def rightEquiv (σ : Set.powersetCard (Fin (m + n)) m) :
    Fin m ⊕ Fin (n + 1) ≃ Fin (m + (n + 1)) :=
  ((Equiv.sumComm (Fin m) (Fin (n + 1))).trans (leftStep n m)).trans
    ((Equiv.optionCongr ((Equiv.sumComm (Fin n) (Fin m)).trans (sumEquiv σ))).trans
      ((finSuccEquiv (m + n)).symm.trans (finCongr (by omega))))

/-- Adjoin the outermost left slot to an ambient shuffle. -/
def consLeft (σ : Set.powersetCard (Fin (m + n)) m) : Set.powersetCard (Fin (m + 1 + n)) (m + 1) :=
  positions (leftEquiv σ)

private theorem sumEquiv_consLeft (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consLeft σ) = leftEquiv σ := by
  apply sumEquiv_positions
  · rw [← Fin.cons_self_tail (fun i => leftEquiv σ (.inl i)), Fin.strictMono_cons]
    constructor
    · intro j
      simp [Fin.tail, leftEquiv, leftStep, Equiv.sumCongr_apply, Fin.lt_def]
    · intro i j hij
      simpa [Fin.tail, leftEquiv, leftStep, Equiv.sumCongr_apply] using! strictMono_inl σ hij
  · intro i j hij
    simpa [leftEquiv, leftStep, Equiv.sumCongr_apply] using! strictMono_inr σ hij

/-- Adjoin the outermost right slot to an ambient shuffle. -/
def consRight (σ : Set.powersetCard (Fin (m + n)) m) : Set.powersetCard (Fin (m + (n + 1))) m :=
  positions (rightEquiv σ)

private theorem sumEquiv_consRight (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consRight σ) = rightEquiv σ := by
  apply sumEquiv_positions
  · intro i j hij
    simpa [rightEquiv, leftStep, Equiv.sumCongr_apply] using! strictMono_inl σ hij
  · rw [← Fin.cons_self_tail (fun j => rightEquiv σ (.inr j)), Fin.strictMono_cons]
    constructor
    · intro j
      simp [Fin.tail, rightEquiv, leftStep, Equiv.sumCongr_apply]
    · intro i j hij
      simpa [Fin.tail, rightEquiv, leftStep, Equiv.sumCongr_apply] using! strictMono_inr σ hij

@[simp]
theorem consLeft_toEquiv_inl_zero (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consLeft σ) (.inl 0) = 0 := by
  rw [sumEquiv_consLeft]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consLeft_toEquiv_inl_succ (σ : Set.powersetCard (Fin (m + n)) m) (i : Fin m) :
    sumEquiv (consLeft σ) (.inl i.succ) = Fin.cast (by lia) (sumEquiv σ (.inl i)).succ := by
  rw [sumEquiv_consLeft]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consLeft_toEquiv_inr (σ : Set.powersetCard (Fin (m + n)) m) (j : Fin n) :
    sumEquiv (consLeft σ) (.inr j) = Fin.cast (by lia) (sumEquiv σ (.inr j)).succ := by
  rw [sumEquiv_consLeft]
  simp [leftEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_toEquiv_inl (σ : Set.powersetCard (Fin (m + n)) m) (i : Fin m) :
    sumEquiv (consRight σ) (.inl i) = Fin.cast (by lia) (sumEquiv σ (.inl i)).succ := by
  rw [sumEquiv_consRight]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_toEquiv_inr_zero (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consRight σ) (.inr 0) = 0 := by
  rw [sumEquiv_consRight]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

@[simp]
theorem consRight_toEquiv_inr_succ (σ : Set.powersetCard (Fin (m + n)) m) (j : Fin n) :
    sumEquiv (consRight σ) (.inr j.succ) = Fin.cast (by lia) (sumEquiv σ (.inr j)).succ := by
  rw [sumEquiv_consRight]
  simp [rightEquiv, leftStep, Equiv.sumCongr_apply]

/-- A shuffle with both families nonempty is determined by its outermost slot and tail. -/
noncomputable def outerEquiv (m n : ℕ) :
    Set.powersetCard (Fin (m + (n + 1))) m ⊕ Set.powersetCard (Fin (m + 1 + n)) (m + 1) ≃
      Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1) :=
  Equiv.ofBijective (Sum.elim consLeft consRight) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
      · intro σ τ h
        apply ext_inl
        intro i
        simpa using congrArg (fun s : Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1) =>
          sumEquiv s (.inl i.succ)) h
      · intro σ τ h
        apply ext_inl
        intro i
        simpa using congrArg (fun s : Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1) =>
          sumEquiv s (.inl i)) h
      · intro σ τ h
        have hzero := congrArg (fun s : Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1) =>
          (sumEquiv s (.inl 0)).val) h
        simp at hzero
    · rw [Fintype.card_sum, card_eq_choose, card_eq_choose, card_eq_choose]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (m + n + 1) m).symm

/-- Split a shuffle sum by the side supplying the outermost slot. -/
theorem sum_succ_succ [AddCommMonoid M] (m n : ℕ)
    (F : Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1) → M) :
    ∑ σ : Set.powersetCard (Fin (m + 1 + (n + 1))) (m + 1), F σ =
      (∑ σ : Set.powersetCard (Fin (m + (n + 1))) m, F (consLeft σ)) +
        ∑ σ : Set.powersetCard (Fin (m + 1 + n)) (m + 1), F (consRight σ) := by
  simpa [outerEquiv] using (Equiv.sum_comp (outerEquiv m n) F).symm

end

end Combinatorics.BinaryShuffle
