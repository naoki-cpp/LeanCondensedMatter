import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.Occupation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis

set_option linter.style.header false

/-!
# Free bosonic Hamiltonian

The occupation representation of dΓ(h) for a diagonal one-particle Hamiltonian
(Lewin–Nam–Rougerie, arXiv:1410.0335, (2.8) and Appendix A). Only the occupied
modes contribute, with no temperature, time evolution or positivity assumption.
-/

namespace SecondQuantization.Bosonic

variable {Mode : Type*}

/-- The free-Hamiltonian eigenvalue `E(n) = Σᵢ n(i) ε(i)`. -/
noncomputable def freeEigenvalue (ε : Mode → ℝ) (n : Occupation Mode) : ℝ :=
  Common.occupationEnergy ε n

/-- The bosonic configuration energy as a finitely supported sum. -/
theorem freeEigenvalue_eq_finsupp_sum (ε : Mode → ℝ) (n : Occupation Mode) :
    freeEigenvalue ε n = n.sum fun i k => (k : ℝ) * ε i := by
  rfl

/-- Nonnegative one-particle energies give nonnegative configuration energies. -/
theorem freeEigenvalue_nonneg (ε : Mode → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (n : Occupation Mode) :
    0 ≤ freeEigenvalue ε n := by
  rw [freeEigenvalue_eq_finsupp_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hε i)

theorem freeEigenvalue_add (ε : Mode → ℝ) (m n : Occupation Mode) :
    freeEigenvalue ε (m + n) = freeEigenvalue ε m + freeEigenvalue ε n := by
  simp only [freeEigenvalue_eq_finsupp_sum]
  exact Finsupp.sum_add_index' (fun i => by simp)
    (fun _ _ _ => by rw [Nat.cast_add, add_mul])

theorem freeEigenvalue_singleOccupation (ε : Mode → ℝ) (i : Mode) :
    freeEigenvalue ε (singleOccupation i) = ε i := by
  simp [freeEigenvalue_eq_finsupp_sum, singleOccupation]

theorem freeEigenvalue_createOccupation (ε : Mode → ℝ) (i : Mode) (n : Occupation Mode) :
    freeEigenvalue ε (createOccupation i n) = freeEigenvalue ε n + ε i := by
  rw [createOccupation, freeEigenvalue_add, freeEigenvalue_singleOccupation]

theorem freeEigenvalue_removeOccupation_of_pos {ε : Mode → ℝ} {i : Mode} {n : Occupation Mode}
    (h : n i ≠ 0) :
    freeEigenvalue ε (removeOccupation i n) = freeEigenvalue ε n - ε i := by
  rw [eq_sub_iff_add_eq, ← freeEigenvalue_createOccupation, createOccupation_removeOccupation_of_pos h]

/-- The free bosonic Hamiltonian, diagonal in the occupation basis. -/
noncomputable def freeHamiltonian (ε : Mode → ℝ) :
    FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (freeEigenvalue ε n : ℂ)

theorem freeHamiltonian_basisState (ε : Mode → ℝ) (n : Occupation Mode) :
    freeHamiltonian ε (basisState n) = (freeEigenvalue ε n : ℂ) • basisState n :=
  Finsupp.diagonalOperator_single _ n

end SecondQuantization.Bosonic
