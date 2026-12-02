module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option linter.style.header false

/-!
# Weighted sums of eigenoperators and orthogonal idempotents

Finite algebraic diagonal-action and orthogonality identities, independent of operator topology.
-/

namespace Algebra

/-- A finite family of diagonal action identities gives a right inverse when the
corresponding projectors resolve the identity and all eigenvalues are nonzero. -/
theorem mul_sum_inv_smul_eq_one_of_diagonal_action
    {K A ι : Type*} [Field K] [Semiring A] [Algebra K A] [Fintype ι]
    (S : A) (P : ι → A) (d : ι → K)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, S * P i = d i • P i)
    (hne : ∀ i, d i ≠ 0) :
    S * (∑ i, (d i)⁻¹ • P i) = 1 := by
  calc
    S * (∑ i, (d i)⁻¹ • P i) = ∑ i, P i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, haction i, smul_smul]
      simp [hne i]
    _ = 1 := hcomplete

/-- Squaring a finite linear combination of orthogonal idempotents squares its coefficients. -/
theorem sum_smul_sq_of_orthogonalIdempotents
    {K A ι : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Fintype ι]
    (P : ι → A) (hP : OrthogonalIdempotents P) (c : ι → K) :
    (∑ i, c i • P i) ^ 2 = ∑ i, c i ^ 2 • P i := by
  classical
  simp [pow_two, Finset.sum_mul, Finset.mul_sum, smul_smul, hP.mul_eq]

end Algebra
