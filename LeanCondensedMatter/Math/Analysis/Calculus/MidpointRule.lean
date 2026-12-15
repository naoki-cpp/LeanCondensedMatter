import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-! # Composite midpoint rule on a uniform interval partition -/

namespace MidpointRule

/-- Zero-based quadrature node. A zero-cell partition has no indices. -/
noncomputable def node (a b : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  a + (b - a) / n * ((i.val : ℝ) + 1 / 2)

/-- Midpoint quadrature is open (DLMF §3.5(iv)): neither endpoint is sampled. -/
theorem node_mem_Ioo {a b : ℝ} (hab : a < b) {n : ℕ} (i : Fin n) : node a b i ∈ Set.Ioo a b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have h := sub_pos.mpr hab
  refine ⟨lt_add_of_pos_right _ (mul_pos (div_pos h hn) (by positivity)), ?_⟩
  unfold node
  rw [add_comm, ← lt_sub_iff_add_lt, div_mul_eq_mul_div, div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left (by linarith) h

end MidpointRule
