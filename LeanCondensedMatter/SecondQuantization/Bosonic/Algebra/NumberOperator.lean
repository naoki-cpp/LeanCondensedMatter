import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR

set_option linter.style.header false

/-!
# Bosonic number operator

The single-mode number operator is `N_i = a_i† a_i`. Its basis states have eigenvalue `n_i`.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- The single-mode number operator `N_i = a_i† a_i`. -/
noncomputable def numberOperator (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  create i * annihilate i

/-- The number-operator eigenvalue equation `N_i |n⟩ = n_i |n⟩`. -/
theorem numberOperator_basisState (i : Mode) (n : Occupation Mode) :
    numberOperator i (basisState n) = (n i : ℂ) • basisState n :=
  create_annihilate_basisState_same i n

/-- The single-mode number operator is the basis-diagonal operator with occupation weight
`n ↦ n i`. This is the canonical bridge from `aᵢ† aᵢ` to the common diagonal-operator API. -/
theorem numberOperator_eq_diagonalOperator (i : Mode) :
    numberOperator i =
      Finsupp.diagonalOperator (fun n : Occupation Mode => (n i : ℂ)) := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [Finsupp.diagonalOperator_single]
  exact numberOperator_basisState i n


end

end Bosonic
end SecondQuantization
