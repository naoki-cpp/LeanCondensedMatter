module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

public section

set_option linter.style.header false

/-!
# Ordered deletion of finite positions

Deleting the head and a nonzero position gives an increasing equivalence with the remaining
positions. In a tail written as `List.ofFn`, deletion and the corresponding sums use the same
increasing index skip `Fin.succAbove`.
-/

namespace Combinatorics
namespace FiniteIndex

/-- Positions left after deleting `0` and a position `j`. Distinctness is needed only when
proving that the result has cardinality `n`. -/
@[expose] def deletedPositions (n : ℕ) (j : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  (Finset.univ.erase 0).erase j

@[simp]
theorem card_deletedPositions (n : ℕ) (j : Fin (n + 2))
    (hzero : j ≠ (0 : Fin (n + 2))) :
    (deletedPositions n j).card = n := by
  have _h₁ : 1 ≤ (Finset.univ : Finset (Fin (n + 2))).card := by simp
  have _h₂ : 1 ≤ (Finset.univ.erase (0 : Fin (n + 2))).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_erase.mpr ⟨hzero, Finset.mem_univ _⟩⟩
  simp [deletedPositions, hzero]

/-- Increasing bijection from `Fin (n)` onto the remaining positions. -/
@[expose] noncomputable def deletedPositionsOrderIso (n : ℕ) (j : Fin (n + 2))
    (hzero : j ≠ (0 : Fin (n + 2))) :
    Fin (n) ≃o deletedPositions n j :=
  (deletedPositions n j).orderIsoOfFin (card_deletedPositions n j hzero)

/-- The increasing enumeration of the remaining positions first skips the deleted nonzero
position in the predecessor coordinates, then skips zero by taking the successor. -/
theorem deletedPositionsOrderIso_apply (n : ℕ) (j : Fin (n + 2)) (hj : j ≠ 0)
    (i : Fin n) :
    (deletedPositionsOrderIso n j hj i : Fin (n + 2)) =
      (((j.pred hj).succAbove i).succ) := by
  rw [deletedPositionsOrderIso, Finset.coe_orderIsoOfFin_apply]
  symm
  apply congrFun (Finset.orderEmbOfFin_unique (card_deletedPositions n j hj)
    (f := fun i : Fin n => ((j.pred hj).succAbove i).succ) ?_
    (Fin.strictMono_succ.comp (Fin.strictMono_succAbove (j.pred hj)))) i
  intro k
  simp only [deletedPositions, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨?_, Fin.succ_ne_zero _⟩
  intro h
  exact Fin.succAbove_ne (j.pred hj) k
    (Fin.succ_injective _ (h.trans (Fin.succ_pred j hj).symm))

/-- Separate the two deleted positions (false for zero, true for the other position) from the
increasingly enumerated remaining positions. -/
@[expose] noncomputable def deletedPositionsSumEquiv (n : ℕ) (j : Fin (n + 2)) (hj : j ≠ 0) :
    Bool ⊕ Fin n ≃ Fin (n + 2) where
  toFun := Sum.elim (fun b => if b then j else 0) (fun i => deletedPositionsOrderIso n j hj i)
  invFun x :=
    if h0 : x = 0 then Sum.inl false
    else if hj' : x = j then Sum.inl true
    else Sum.inr ((deletedPositionsOrderIso n j hj).symm
      ⟨x, by simp [deletedPositions, h0, hj']⟩)
  left_inv := by
    rintro (b | i)
    · cases b <;> simp [hj]
    · have hm := Finset.mem_erase.mp (deletedPositionsOrderIso n j hj i).property
      simp [hm.1, (Finset.mem_erase.mp hm.2).1]
  right_inv := by
    intro x
    by_cases h0 : x = 0
    · subst x
      rfl
    · by_cases hxj : x = j
      · subst x
        simp [hj]
      · simp [h0, hxj]

end FiniteIndex
end Combinatorics

namespace List

/-- Erasing an entry from `List.ofFn C` restricts `C` along `Fin.succAbove`. -/
theorem eraseIdx_ofFn_eq_ofFn_succAbove {α : Type*} {m : ℕ}
    (C : Fin (m + 1) → α) (j : Fin (m + 1)) :
    (List.ofFn C).eraseIdx (j : ℕ) = List.ofFn (fun i : Fin m => C (j.succAbove i)) := by
  apply List.ext_getElem
  · have _hlen : 1 ≤ (List.ofFn C).length := by simp
    simp only [List.length_eraseIdx, List.length_ofFn, j.isLt, ite_true, Nat.add_sub_cancel]
  · intro i hi hj
    simp only [List.getElem_eraseIdx, List.getElem_ofFn, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split <;> rfl

/-- Reindex a sum over the single-position erasures of an indexed list. The summand can
use the original index and entry as well as the order-preserving erased list. -/
theorem sum_eraseIdx_ofFn {α M : Type*} [AddCommMonoid M] {m : ℕ}
    (C : Fin (m + 1) → α) (f : ℕ → α → List α → M) :
    (∑ j : Fin (List.ofFn C).length,
      f j ((List.ofFn C)[(j : ℕ)]'j.isLt) ((List.ofFn C).eraseIdx j)) =
      ∑ j : Fin (m + 1), f j (C j) (List.ofFn fun i : Fin m => C (j.succAbove i)) := by
  rw [← Equiv.sum_comp (finCongr (List.length_ofFn (f := C)).symm)]
  refine congrArg (Finset.sum (Finset.univ : Finset (Fin (m + 1)))) (funext fun j => ?_)
  simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn, eraseIdx_ofFn_eq_ofFn_succAbove]

end List
