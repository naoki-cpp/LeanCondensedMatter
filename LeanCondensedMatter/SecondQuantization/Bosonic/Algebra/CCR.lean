import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra

set_option linter.style.header false

/-!
# Canonical commutation relations and mode occupations

The bosonic creation and annihilation operators satisfy `[a_i,a_j]=0`, `[a_i†,a_j†]=0`, and
`[a_i,a_j†]=δ_ij`. The occupation-basis proofs establish these relations using the generic
commutator algebra in `Algebra.ScalarExchange`. The same diagonal ladder product gives the
single-mode number operator, independently of any choice of dispersion.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- File-local classical decidable equality for mode comparisons in the CCR proofs. -/
local instance instDecidableEqCCR : DecidableEq Mode := Classical.decEq Mode

/-- The square-root normalization factor squares to its natural-number argument. -/
theorem sqrt_natCast_mul_self (k : ℕ) :
    (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
  have h : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  exact_mod_cast h

/-! ## `[a_i†, a_j†] = 0` -/

theorem comm_create_create (i j : Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (create i) (create j) = 0 := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [LinearMap.zero_apply]
  rw [ScalarExchange.qCommutator_apply, one_smul]
  rcases eq_or_ne i j with rfl | hij
  · exact sub_self _
  rw [create_basisState_eq, map_smul, create_basisState_eq, create_basisState_eq, map_smul,
    create_basisState_eq, createOccupation_apply_ne hij, createOccupation_apply_ne hij.symm,
    smul_smul, smul_smul, createOccupation_comm i j n, mul_comm, sub_self]

/-! ## `[a_i, a_j] = 0` -/

theorem comm_annihilate_annihilate (i j : Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (annihilate i) (annihilate j) = 0 := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [LinearMap.zero_apply]
  rw [ScalarExchange.qCommutator_apply, one_smul]
  rcases eq_or_ne i j with rfl | hij
  · exact sub_self _
  rw [annihilate_basisState_eq, map_smul, annihilate_basisState_eq,
    annihilate_basisState_eq, map_smul, annihilate_basisState_eq,
    removeOccupation_apply_ne hij, removeOccupation_apply_ne hij.symm,
    smul_smul, smul_smul, removeOccupation_comm i j, mul_comm, sub_self]

/-! ## `[a_i, a_j†] = δ_ij` -/

/-- `a_i a_i†` acts diagonally with eigenvalue `n_i + 1`. -/
theorem annihilate_create_basisState_same (i : Mode) (n : Occupation Mode) :
    annihilate i (create i (basisState n)) = ((n i : ℂ) + 1) • basisState n := by
  rw [create_basisState_eq, map_smul, annihilate_basisState_eq,
    removeOccupation_createOccupation, createOccupation_apply_same, smul_smul,
    ← Nat.cast_add_one, sqrt_natCast_mul_self, Nat.cast_add_one]

/-- `a_i† a_i` acts diagonally with eigenvalue `n_i`. -/
theorem create_annihilate_basisState_same (i : Mode) (n : Occupation Mode) :
    create i (annihilate i (basisState n)) = (n i : ℂ) • basisState n := by
  by_cases h : n i = 0
  · rw [annihilate_basisState_of_zero h, map_zero, h]
    simp
  · have hcount := congrArg (fun m : Occupation Mode => m i)
      (createOccupation_removeOccupation_of_pos h)
    rw [createOccupation_apply_same] at hcount
    rw [annihilate_basisState_eq, map_smul, create_basisState_eq,
      createOccupation_removeOccupation_of_pos h, ← Nat.cast_add_one, hcount,
      smul_smul, sqrt_natCast_mul_self]

theorem comm_annihilate_create (i j : Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (annihilate i) (create j) =
      if i = j then
        (LinearMap.id : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
      else 0 := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [ScalarExchange.qCommutator_apply, one_smul]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, LinearMap.id_apply, annihilate_create_basisState_same,
      create_annihilate_basisState_same, ← sub_smul, add_sub_cancel_left, one_smul]
  · rw [ite_eq_right hij, LinearMap.zero_apply, create_basisState_eq, map_smul,
      annihilate_basisState_eq,
      createOccupation_apply_ne hij, annihilate_basisState_eq, map_smul, create_basisState_eq,
      removeOccupation_apply_ne hij.symm, removeOccupation_createOccupation_of_ne hij n,
      smul_smul, smul_smul, mul_comm, sub_self]

/-! ## Mode number operator -/

/-- The single-mode number operator `Nᵢ = aᵢ† aᵢ` on algebraic Fock space.
Compare Lewin–Nam–Rougerie, arXiv:1410.0335, Appendix A (p. 46). -/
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

/-- The bosonic creation and annihilation operators on algebraic Fock space satisfy the CCR. -/
noncomputable def exchangeAlgebra {Mode : Type*} [DecidableEq Mode] :
    Common.ExchangeAlgebra Common.Statistics.boson Mode (Module.End ℂ (FockSpace Mode)) where
  annihilate := annihilate
  create := create
  annihilate_create i j := by
    by_cases h : i = j <;> simpa [h, Module.End.one_eq_id] using comm_annihilate_create i j
  annihilate_annihilate i j := by
    simpa using comm_annihilate_annihilate i j
  create_create i j := by
    simpa using comm_create_create i j

end Bosonic
end SecondQuantization
