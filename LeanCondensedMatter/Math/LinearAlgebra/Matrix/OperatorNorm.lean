import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option linter.style.header false

/-!
# Entrywise bounds for the maximum row-sum norm

The constants depend only on the number of columns.
-/

namespace Matrix

open scoped Matrix.Norms.Operator NNReal

variable {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]

private theorem linfty_opNorm_le_of_row_sum_le {A : Matrix m n α} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [linfty_opNorm_def]
  let d : ℝ≥0 := ⟨c, hc⟩
  change ((↑(Finset.univ.sup fun i : m => ∑ j, ‖A i j‖₊) : ℝ)) ≤ (d : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sum]
    exact h i)

/-- A uniform entry bound controls the maximum row sum. -/
theorem linfty_opNorm_le_card_mul_of_entry_le {A : Matrix m n α} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ Fintype.card n * c := by
  apply linfty_opNorm_le_of_row_sum_le (by positivity)
  intro i
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j)

/-- Rowwise Cauchy–Schwarz bounds the squared operator norm by the sum of
squared entry norms times the number of columns. -/
theorem linfty_opNorm_sq_le_card_mul_sum_sq (A : Matrix m n α) :
    ‖A‖ ^ 2 ≤ Fintype.card n * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let S := (Fintype.card n : ℝ) * ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hrow (i : m) : 0 ≤ ∑ j, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hrow i)
  apply (Real.le_sqrt (norm_nonneg A) hS).mp
  apply linfty_opNorm_le_of_row_sum_le (Real.sqrt_nonneg _)
  intro i
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (Fintype.card n : ℝ) * ∑ j, ‖A i j‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : n => (1 : ℝ))
        (fun j => ‖A i j‖)
    _ ≤ S := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k => ∑ j, ‖A k j‖ ^ 2)
        (fun k _ => hrow k) (Finset.mem_univ i)) (Nat.cast_nonneg _)

end Matrix
