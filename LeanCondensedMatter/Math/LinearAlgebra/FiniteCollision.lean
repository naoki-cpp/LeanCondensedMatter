import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Finite gain-loss collision operators

A symmetric weighted transition kernel yields a conservative gain-minus-loss
operator on a finite state space, independently of any angular geometry.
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
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A gain eigenmode with constant loss rate is a collision eigenmode. -/
theorem finiteCollision_of_gain (kernel : Ω → Ω → ℝ) (f : Ω → ℝ)
    (total gain : ℝ) (p : Ω)
    (htotal : ∑ q, kernel p q = total)
    (hgain : ∑ q, kernel p q * f q = gain * f p) :
    finiteCollision kernel f p = (gain - total) * f p := by
  rw [finiteCollision_eq, htotal, hgain]
  ring

/-- A symmetric finite transition kernel conserves total occupation.
Nonnegativity of the kernel is not needed for this cancellation. -/
theorem sum_finiteCollision_eq_zero (kernel : Ω → Ω → ℝ) (f : Ω → ℝ)
    (hsym : ∀ p q, kernel p q = kernel q p) :
    ∑ p, finiteCollision kernel f p = 0 := by
  have h : (∑ p, ∑ q, kernel p q * f q) = ∑ p, ∑ q, kernel p q * f p := by
    calc
      _ = ∑ q, ∑ p, kernel p q * f q := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro p _
        rw [hsym p q]
  simp only [finiteCollision, mul_sub, Finset.sum_sub_distrib]
  rw [h, sub_self]
