import LeanCondensedMatter.QuantumTheory.POVM.Expectation

/-!
# Discrete projection-valued measurements

A PVM is a POVM whose effects are idempotent and pairwise orthogonal. Its finite real-valued
first moment has the corresponding eigenvalue on each projection range. No finite-dimensional
hypothesis is imposed here.
-/

noncomputable section

namespace QuantumTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable discrete projection-valued measurement. Positivity in the underlying POVM already
supplies self-adjointness. -/
structure PVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Type*) [Countable M] extends POVM H M where
  idempotent : ∀ m, E m * E m = E m
  orthogonal : ∀ m n, m ≠ n → E m * E n = 0

namespace PVM

variable {M : Type*} [Fintype M]

/-- Each PVM projection lies in the corresponding eigenspace of the first-moment observable. -/
theorem firstMoment_mul_effect (P : PVM H M) (f : M → ℝ) (m : M) :
    P.toPOVM.firstMoment f * P.E m = (f m : ℂ) • P.E m := by
  classical
  rw [POVM.firstMoment, Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [Finset.sum_eq_single m]
  · rw [P.idempotent m]
  · intro n _ hn
    rw [P.orthogonal n m hn, smul_zero]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

end PVM

end QuantumTheory
