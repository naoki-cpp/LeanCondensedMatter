import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

/-! # Finite gain-loss collision operators

The gain-minus-loss operator conserves the unweighted sum exactly when
each state has equal total incoming and outgoing weights. This is linear algebra
over a commutative ring; the real transition rates in the kinetic models are special cases.
-/

open scoped BigOperators

variable {Ω R : Type*} [Fintype Ω] [CommRing R]

/-- Gain-minus-loss action of a finite transition kernel. -/
def finiteCollision (kernel : Ω → Ω → R) : (Ω → R) →ₗ[R] (Ω → R) where
  toFun f p := ∑ q, kernel p q * (f q - f p)
  map_add' f g := by ext p; simp [add_sub_add_comm, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext p; simp [smul_eq_mul, ← mul_sub, Finset.mul_sum, mul_left_comm]

theorem finiteCollision_eq (kernel : Ω → Ω → R) (f : Ω → R) (p : Ω) :
    finiteCollision kernel f p =
      (∑ q, kernel p q * f q) - (∑ q, kernel p q) * f p := by
  simp [finiteCollision, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Conservation for every input is equivalent to balance of the row and
column sums. Pointwise symmetry suffices but is not necessary. -/
theorem sum_finiteCollision_eq_zero_iff (kernel : Ω → Ω → R) :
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
