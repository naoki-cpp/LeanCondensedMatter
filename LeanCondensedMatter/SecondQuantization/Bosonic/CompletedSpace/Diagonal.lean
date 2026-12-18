import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.NumberOperator
import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal

set_option linter.style.header false

/-!
# Bosonic diagonal operators on completed Fock space

The single-mode number operator and free Hamiltonian are realized as maximal diagonal
`LinearPMap` operators on their natural weighted `ℓ²` domains; no boundedness or
unboundedness assumption on the dispersion is required.

The finite-support algebraic Fock space lies in both domains, and the completed operators agree
there with the existing algebraic bosonic number operator and free Hamiltonian.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- Single-mode bosonic number operator on completed Fock space. -/
noncomputable def completedNumberOperator (i : Mode) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode :=
  Common.completedDiagonalOperator fun n : Occupation Mode => (n i : ℂ)

/-- Free bosonic Hamiltonian on completed Fock space. -/
noncomputable def completedFreeHamiltonian (ε : Mode → ℝ) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode :=
  Common.completedDiagonalOperator fun n : Occupation Mode => (freeEigenvalue ε n : ℂ)

/-- On the finite-support core, the completed single-mode number operator agrees with the algebraic
operator `aᵢ† aᵢ`. -/
theorem completedNumberOperator_comp_algebraicCore (i : Mode) :
    (completedNumberOperator i).toFun.comp
        (Common.algebraicToCompletedDiagonalDomain
          (fun n : Occupation Mode => (n i : ℂ))) =
      Common.algebraicToCompleted.comp (numberOperator i) := by
  rw [numberOperator_eq_diagonalOperator]
  exact Common.completedDiagonalOperator_comp_algebraicCore (fun n : Occupation Mode => (n i : ℂ))

end
end Bosonic
end SecondQuantization
