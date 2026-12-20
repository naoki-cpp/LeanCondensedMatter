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

/-- A gain-minus-loss operator annihilates constant functions. -/
@[simp] theorem finiteCollision_const (kernel : Ω → Ω → R) (c : R) (p : Ω) :
    finiteCollision kernel (fun _ => c) p = 0 := by
  simp [finiteCollision]

/-- A symmetric kernel lets one move the collision action to the test function
under the unweighted bilinear pairing. No positivity is needed. -/
theorem sum_mul_finiteCollision_eq_sum_finiteCollision_mul (kernel : Ω → Ω → R)
    (h : ∀ p q, kernel p q = kernel q p) (f g : Ω → R) :
    (∑ p, f p * finiteCollision kernel g p) = ∑ p, finiteCollision kernel f p * g p := by
  simp_rw [finiteCollision_eq, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => by rw [h p q]; ac_rfl
  · exact Finset.sum_congr rfl fun _ _ => by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- The symmetric gain-loss form is minus the squared pairwise difference.
The factor two makes the identity valid even without division. -/
theorem two_mul_sum_mul_finiteCollision_eq_neg_sum_sq (kernel : Ω → Ω → R)
    (h : ∀ p q, kernel p q = kernel q p) (f : Ω → R) :
    2 * (∑ p, f p * finiteCollision kernel f p) =
      - ∑ p, ∑ q, kernel p q * (f q - f p) ^ 2 := by
  have hforward :
      (∑ p, ∑ q, f p * (kernel p q * (f q - f p))) =
        ∑ p, f p * finiteCollision kernel f p := by
    simp [finiteCollision, Finset.mul_sum]
  have hreverse :
      (∑ p, ∑ q, f q * (kernel p q * (f p - f q))) =
        ∑ p, f p * finiteCollision kernel f p := by
    rw [← hforward, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => by rw [h q p]
  calc
    _ = (∑ p, ∑ q, f p * (kernel p q * (f q - f p))) +
        (∑ p, ∑ q, f q * (kernel p q * (f p - f q))) := by
      rw [hforward, hreverse, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsub : f p - f q = -(f q - f p) := by rw [neg_sub]
      rw [hsub, mul_neg, mul_neg, ← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← sub_mul,
        ← sub_mul, hsub, neg_mul, pow_two]
      rw [neg_mul, mul_assoc]
      ac_rfl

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

/-- A symmetric kernel leaves the unweighted mean unchanged. -/
theorem sum_finiteCollision_eq_zero_of_symmetric (kernel : Ω → Ω → R)
    (h : ∀ p q, kernel p q = kernel q p) (f : Ω → R) :
    (∑ p, finiteCollision kernel f p) = 0 := by
  simpa using sum_mul_finiteCollision_eq_sum_finiteCollision_mul kernel h (fun _ => 1) f
