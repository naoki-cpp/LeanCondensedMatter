import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.Occupation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Finsupp.LSum

set_option linter.style.header false

/-!
# Bosonic creation and annihilation operators

Creation and annihilation are defined on occupation-number basis states and extended linearly to
`FockSpace Mode`. Their basis-state normalization is

`a_i† |n⟩ = √(n_i + 1) |n + e_i⟩`,
`a_i |n⟩ = √n_i |n - e_i⟩`.

The square-root factors give the standard canonical commutation relations and make
`a_i† a_i` act with eigenvalue `n_i`.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- File-local classical decidable equality, kept out of public theorem signatures. -/
local instance instDecidableEqCreationAnnihilation : DecidableEq Mode := Classical.decEq Mode

/-- The creation operator at mode `i`. -/
noncomputable def create (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  Finsupp.lift (FockSpace Mode) ℂ (Occupation Mode) fun n =>
    (Real.sqrt (n i + 1 : ℝ) : ℂ) • basisState (createOccupation i n)

/-- The annihilation operator at mode `i`. -/
noncomputable def annihilate (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  Finsupp.lift (FockSpace Mode) ℂ (Occupation Mode) fun n =>
    (Real.sqrt (n i : ℝ) : ℂ) • basisState (removeOccupation i n)

/-- Creation raises the occupation at mode `i`. -/
theorem create_basisState_eq (i : Mode) (n : Occupation Mode) :
    create i (basisState n) = (Real.sqrt (n i + 1 : ℝ) : ℂ) • basisState (createOccupation i n) := by
  exact congrFun ((Finsupp.lift (FockSpace Mode) ℂ (Occupation Mode)).symm_apply_apply
    (fun m => (Real.sqrt (m i + 1 : ℝ) : ℂ) • basisState (createOccupation i m))) n

/-- The factor `√nᵢ` kills the zero-occupation state without a separate branch. -/
theorem annihilate_basisState_eq (i : Mode) (n : Occupation Mode) :
    annihilate i (basisState n) =
      (Real.sqrt (n i : ℝ) : ℂ) • basisState (removeOccupation i n) := by
  exact congrFun ((Finsupp.lift (FockSpace Mode) ℂ (Occupation Mode)).symm_apply_apply
    (fun m => (Real.sqrt (m i : ℝ) : ℂ) • basisState (removeOccupation i m))) n

@[simp]
theorem annihilate_basisState_of_zero {i : Mode} {n : Occupation Mode} (h : n i = 0) :
    annihilate i (basisState n) = 0 := by
  simp [annihilate_basisState_eq, h]

/-- Matrix coefficients of bosonic creation are supported on the raised occupation state. -/
theorem matrixCoeff_create (i : Mode) (m n : Occupation Mode) :
    Common.matrixCoeff (create i) m n =
      if m = createOccupation i n then (Real.sqrt (n i + 1 : ℝ) : ℂ) else 0 := by
  convert Common.matrixCoeff_eq_ite_of_basisState_smul (m := m) (create_basisState_eq i n) using 1
  congr 1

/-- Matrix coefficients of bosonic annihilation are supported on the lowered occupation state. -/
theorem matrixCoeff_annihilate (i : Mode) (m n : Occupation Mode) :
    Common.matrixCoeff (annihilate i) m n =
      if m = removeOccupation i n then (Real.sqrt (n i : ℝ) : ℂ) else 0 := by
  convert Common.matrixCoeff_eq_ite_of_basisState_smul (m := m) (annihilate_basisState_eq i n) using 1
  congr 1

/-- Creating a particle from the vacuum gives the corresponding one-particle basis state. -/
@[simp]
theorem create_fockVacuum (i : Mode) :
    create i (basisState (vacuum : Occupation Mode)) = basisState (singleOccupation i) := by
  simp [create_basisState_eq, vacuum, createOccupation]

@[simp]
theorem annihilate_fockVacuum (i : Mode) :
    annihilate i (basisState (vacuum : Occupation Mode)) = 0 :=
  annihilate_basisState_of_zero (by simp [vacuum])

end

end Bosonic
end SecondQuantization
