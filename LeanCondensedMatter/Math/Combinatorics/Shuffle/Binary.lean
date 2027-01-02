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

private def shift {k t : ℕ} (h : k + 1 = t) : Fin k ↪ Fin t :=
  ⟨fun i => Fin.cast h i.succ, by intro i j hij; exact Fin.ext (Nat.succ.inj (congrArg Fin.val hij))⟩

private theorem shift_pos {k t : ℕ} [NeZero t] (h : k + 1 = t) (i : Fin k) :
    0 < shift h i := Nat.zero_lt_succ i.val

private theorem shift_mono {k t : ℕ} (h : k + 1 = t) : StrictMono (shift h) :=
  fun i j hij => Nat.succ_lt_succ (show i.val < j.val from hij)

private theorem zero_notMem_shift {k t : ℕ} [NeZero t] (h : k + 1 = t) (s : Finset (Fin k)) :
    0 ∉ s.map (shift h) := by
  intro hz
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
  exact (shift_pos h i).ne' hi

/-- Shift the selected positions and include the new first position. -/
def consLeft (σ : Set.powersetCard (Fin (m + n)) m) : Set.powersetCard (Fin (m + 1 + n)) (m + 1) :=
  ⟨insert 0 (σ.val.map (shift (by omega))),
    (Finset.card_insert_of_notMem (zero_notMem_shift (t := m + 1 + n) (by omega) σ.val)).trans
      (congrArg Nat.succ ((Finset.card_map _).trans σ.property))⟩ := Finset.mem_map.mp h
      exact (shift_pos (t := m + 1 + n) (by omega) i).ne' hi⟩

/-- Shift the selected positions, leaving the first position in the complement. -/
def consRight (σ : Set.powersetCard (Fin (m + n)) m) : Set.powersetCard (Fin (m + (n + 1))) m :=
  ⟨σ.val.map (shift rfl), (Finset.card_map _).trans σ.property⟩

private theorem prepend {k t : ℕ} [NeZero t] {s : Finset (Fin t)} (hs : s.card = k + 1)
    (f : Fin k → Fin t) (hzero : 0 ∈ s) (hm : ∀ i, f i ∈ s)
    (hp : ∀ i, 0 < f i) (hf : StrictMono f) :
    (fun i => s.orderEmbOfFin hs i) = Fin.cons 0 f := by
  symm
  apply Finset.orderEmbOfFin_unique hs
  · intro i
    cases i using Fin.cases with
    | zero => exact hzero
    | succ j => exact hm j
  · exact Fin.strictMono_cons.mpr ⟨hp, hf⟩

private theorem leftHead (σ : Set.powersetCard (Fin (m + n)) m) :
    (fun i => sumEquiv (consLeft σ) (.inl i)) =
      Fin.cons 0 (fun i => shift (by omega) (sumEquiv σ (.inl i))) :=
  prepend (consLeft σ).property _ (Finset.mem_insert_self ..)
    (fun i => Finset.mem_insert_of_mem (Finset.mem_map_of_mem _
      (σ.val.orderIsoOfFin σ.property i).property))
    (fun _ => shift_pos (k := m + n) (by omega) _) ((shift_mono (k := m + n) (by omega)).comp (strictMono_inl σ))

private theorem rightMem (σ : Set.powersetCard (Fin (m + n)) m) {t : ℕ}
    (h : m + n + 1 = t) (j : Fin n) :
    shift h (sumEquiv σ (.inr j)) ∉ σ.val.map (shift h) := by
  intro hj
  obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hj
  exact (Finset.mem_sdiff.mp (((Finset.univ \ σ.val).orderIsoOfFin (card_sdiff σ) j).property)).2
    (show sumEquiv σ (.inr j) ∈ σ.val from (shift h).injective he ▸ hi)

private theorem rightHead (σ : Set.powersetCard (Fin (m + n)) m) :
    (fun j => sumEquiv (consRight σ) (.inr j)) =
      Fin.cons 0 (fun j => shift rfl (sumEquiv σ (.inr j))) :=
  prepend (card_sdiff (consRight σ)) _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, zero_notMem_shift rfl σ.val⟩)
    (fun j => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, rightMem σ rfl j⟩)
    (fun _ => shift_pos rfl _) ((shift_mono rfl).comp (strictMono_inr σ))

@[simp]
theorem consLeft_toEquiv_inl_zero (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consLeft σ) (.inl 0) = 0 :=
  congrFun (leftHead σ) 0

@[simp]
theorem consLeft_toEquiv_inl_succ (σ : Set.powersetCard (Fin (m + n)) m) (i : Fin m) :
    sumEquiv (consLeft σ) (.inl i.succ) = Fin.cast (by lia) (sumEquiv σ (.inl i)).succ :=
  congrFun (leftHead σ) i.succ

@[simp]
theorem consLeft_toEquiv_inr (σ : Set.powersetCard (Fin (m + n)) m) (j : Fin n) :
    sumEquiv (consLeft σ) (.inr j) = Fin.cast (by lia) (sumEquiv σ (.inr j)).succ := by
  symm
  refine congrFun (Finset.orderEmbOfFin_unique (card_sdiff (consLeft σ))
    (f := fun q => shift (by omega) (sumEquiv σ (.inr q))) ?_
    ((shift_mono (k := m + n) (by omega)).comp (strictMono_inr σ))) j
  intro q
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  exact fun h => (Finset.mem_insert.mp h).elim (shift_pos (k := m + n) (by omega) _).ne' (rightMem σ _ q)

@[simp]
theorem consRight_toEquiv_inl (σ : Set.powersetCard (Fin (m + n)) m) (i : Fin m) :
    sumEquiv (consRight σ) (.inl i) = Fin.cast (by lia) (sumEquiv σ (.inl i)).succ := by
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (consRight σ).property
    (f := fun q => shift rfl (sumEquiv σ (.inl q)))
    (fun q => Finset.mem_map_of_mem _ (σ.val.orderIsoOfFin σ.property q).property)
    ((shift_mono rfl).comp (strictMono_inl σ))) i

@[simp]
theorem consRight_toEquiv_inr_zero (σ : Set.powersetCard (Fin (m + n)) m) :
    sumEquiv (consRight σ) (.inr 0) = 0 :=
  congrFun (rightHead σ) 0

@[simp]
theorem consRight_toEquiv_inr_succ (σ : Set.powersetCard (Fin (m + n)) m) (j : Fin n) :
    sumEquiv (consRight σ) (.inr j.succ) = Fin.cast (by lia) (sumEquiv σ (.inr j)).succ :=
  congrFun (rightHead σ) j.succ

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

end

end Combinatorics.BinaryShuffle
