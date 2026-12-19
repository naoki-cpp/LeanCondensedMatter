module

public import Mathlib.Data.Fin.SuccPred

public section

set_option linter.style.header false

/-!
# Erasing one `Fin`-indexed entry

`List.ofFn`, erased at position `j`, is `List.ofFn` composed with `Fin.succAbove j`.  The theorem is
placed in the `List` namespace while its implementation file belongs to finite-index combinatorics.
-/

namespace List

/-- Erasing an entry from `List.ofFn C` restricts `C` along `Fin.succAbove`. -/
theorem eraseIdx_ofFn_eq_ofFn_succAbove {α : Type*} {m : ℕ}
    (C : Fin (m + 1) → α) (j : Fin (m + 1)) :
    (List.ofFn C).eraseIdx (j : ℕ) = List.ofFn (fun i : Fin m => C (j.succAbove i)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, j.isLt]
  · intro i hi hj
    simp only [List.getElem_eraseIdx, List.getElem_ofFn, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split <;> rfl

end List
