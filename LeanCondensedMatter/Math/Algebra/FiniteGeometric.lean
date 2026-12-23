import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum

set_option linter.style.header false

/-!
# Finite geometric expansion of an affine equation
-/

namespace Algebra

open scoped BigOperators

/-- An exact finite expansion of a left-multiplicative affine equation with a scalar
coefficient. The remainder retains the original solution; neither invertibility nor
commutativity of the target ring is needed. The unweighted equation is the case `z = 1`. -/
theorem eq_sum_smul_pow_mul_add_of_eq_add_smul_mul {R B : Type*}
    [CommSemiring R] [Ring B] [Algebra R B]
    (z : R) (P F G : B) (h : G = F + z • (P * G)) (n : ℕ) :
    G = (∑ k ∈ Finset.range n, z ^ k • (P ^ k * F)) + z ^ n • (P ^ n * G) := by
  have hF : F = (1 - z • P) * G := by
    simpa only [sub_mul, one_mul, smul_mul_assoc] using eq_sub_of_add_eq h.symm
  have hsum : G = (∑ k ∈ Finset.range n, (z • P) ^ k) * F + (z • P) ^ n * G := by
    rw [hF, ← mul_assoc, geom_sum_mul_neg, sub_mul, one_mul, sub_add_cancel]
  simpa only [Finset.sum_mul, smul_pow, smul_mul_assoc] using hsum

end Algebra
