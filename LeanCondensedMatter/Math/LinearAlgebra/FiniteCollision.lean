import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

/-! # Finite gain-loss collision operators

The gain-minus-loss operator conserves the unweighted sum exactly when
each state has equal total incoming and outgoing weights.
-/

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Gain-minus-loss action of a finite transition kernel. -/
def finiteCollision (kernel : Ω → Ω → ℝ) (f : Ω → ℝ) (p : Ω) : ℝ :=
  ∑ q, kernel p q * (f q - f p)

theorem finiteCollision_eq (kernel : Ω → Ω → ℝ) (f : Ω → ℝ) (p : Ω) :
    finiteCollision kernel f p =
      (∑ q, kernel p q * f q) - (∑ q, kernel p q) * f p := by
  simp [finiteCollision, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Multiplying the state by a scalar commutes with finite scattering. -/
theorem finiteCollision_const_mul
    (kernel : Ω → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) (p : Ω) :
    finiteCollision kernel (fun q => c * f q) p =
      c * finiteCollision kernel f p := by
  simp only [finiteCollision, ← mul_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A gain eigenmode with constant loss rate is a collision eigenmode. -/
theorem finiteCollision_of_gain (kernel : Ω → Ω → ℝ) (f : Ω → ℝ)
    (total gain : ℝ) (p : Ω)
    (htotal : ∑ q, kernel p q = total)
    (hgain : ∑ q, kernel p q * f q = gain * f p) :
    finiteCollision kernel f p = (gain - total) * f p := by
  rw [finiteCollision_eq, htotal, hgain, sub_mul]

/-- Conservation for every input is equivalent to balance of the row and
column sums. Pointwise symmetry suffices but is not necessary. -/
theorem sum_finiteCollision_eq_zero_iff (kernel : Ω → Ω → ℝ) :
    (∀ f, ∑ p, finiteCollision kernel f p = 0) ↔
      ∀ p, ∑ q, kernel q p = ∑ q, kernel p q := by
  classical
  simp_rw [finiteCollision_eq, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro h p
    simpa [mul_ite] using h (fun q => if q = p then 1 else 0)
  · intro h f
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h]
