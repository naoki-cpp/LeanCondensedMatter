import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option linter.style.header false

/-!
# Bounded operators on completed fermionic Fock space

The occupation toggle carries the same preceding-mode sign as the algebraic ladders
(Bravyi–Kitaev, §2, (1)). Creation retains occupied outputs, annihilation empty outputs.
The bounded maps agree with the ladders on the dense core and are Hilbert adjoints.
-/

namespace SecondQuantization
namespace Fermionic

noncomputable section

variable {Mode : Type*}

private theorem algebraicToCompleted_basisState' (n : Occupation Mode) :
    algebraicToCompleted (basisState n) = completedBasisState n := by
  simpa [algebraicToCompleted, basisState, completedBasisState] using
    (Common.algebraicToCompleted_basisState (Config := Occupation Mode) n)

variable [LinearOrder Mode]

@[simp]
theorem norm_fermionSign_complex (i : Mode) (n : Occupation Mode) :
    ‖(fermionSign i n : ℂ)‖ = 1 := by
  simp [fermionSign]

private noncomputable def completedSignedToggle (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  (Common.completedPhaseMultiplier
      (fun n : Occupation Mode => (fermionSign i (toggleOccupation i n) : ℂ))
      (fun n => norm_fermionSign_complex i (toggleOccupation i n))).toContinuousLinearMap *
    (Common.completedReindex (toggleOccupationEquiv i)).toContinuousLinearMap

private theorem completedSignedToggle_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedSignedToggle i ψ n =
      (fermionSign i (toggleOccupation i n) : ℂ) * ψ (toggleOccupation i n) := by
  simp [completedSignedToggle, ContinuousLinearMap.mul_def, toggleOccupationEquiv_apply]

/-- Bounded fermionic creation on completed Fock space. -/
noncomputable def completedCreate (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedCoordinateProjection (fun n : Occupation Mode => i ∈ n) *
    completedSignedToggle i

/-- Bounded fermionic annihilation on completed Fock space. -/
noncomputable def completedAnnihilate (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedCoordinateProjection (fun n : Occupation Mode => i ∉ n) *
    completedSignedToggle i

@[simp]
theorem completedCreate_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedCreate i ψ n =
      if i ∈ n then (fermionSign i (toggleOccupation i n) : ℂ) * ψ (toggleOccupation i n) else 0 := by
  classical
  simp [completedCreate, ContinuousLinearMap.mul_def, completedSignedToggle_apply,
    Common.completedCoordinateProjection_apply]

@[simp]
theorem completedAnnihilate_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedAnnihilate i ψ n =
      if i ∉ n then (fermionSign i (toggleOccupation i n) : ℂ) * ψ (toggleOccupation i n) else 0 := by
  classical
  simp [completedAnnihilate, ContinuousLinearMap.mul_def, completedSignedToggle_apply,
    Common.completedCoordinateProjection_apply]

private theorem completedSignedToggle_basisState (i : Mode) (n : Occupation Mode) :
    completedSignedToggle i (completedBasisState n) =
      (fermionSign i n : ℂ) • completedBasisState (toggleOccupation i n) := by
  change
    Common.completedPhaseMultiplier
        (fun m : Occupation Mode => (fermionSign i (toggleOccupation i m) : ℂ))
        (fun m => norm_fermionSign_complex i (toggleOccupation i m))
        (Common.completedReindex (toggleOccupationEquiv i) (completedBasisState n)) =
      (fermionSign i n : ℂ) • completedBasisState (toggleOccupation i n)
  simp only [completedBasisState]
  rw [Common.completedReindex_basisState, toggleOccupationEquiv_symm]
  rw [Common.completedPhaseMultiplier_basisState, toggleOccupationEquiv_apply]
  rw [toggleOccupation_involutive]

@[simp]
theorem completedCreate_basisState_of_mem {i : Mode} {n : Occupation Mode} (hi : i ∈ n) :
    completedCreate i (completedBasisState n) = 0 := by
  rw [completedCreate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  simp [completedBasisState, Common.completedCoordinateProjection_basisState, hi, removeOccupation]

@[simp]
theorem completedCreate_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (hi : i ∉ n) :
    completedCreate i (completedBasisState n) =
      (fermionSign i n : ℂ) • completedBasisState (insertOccupation i n) := by
  rw [completedCreate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  simp [completedBasisState, Common.completedCoordinateProjection_basisState, hi, insertOccupation]

@[simp]
theorem completedAnnihilate_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (hi : i ∉ n) :
    completedAnnihilate i (completedBasisState n) = 0 := by
  rw [completedAnnihilate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  simp [completedBasisState, Common.completedCoordinateProjection_basisState, hi, insertOccupation]

@[simp]
theorem completedAnnihilate_basisState_of_mem {i : Mode} {n : Occupation Mode} (hi : i ∈ n) :
    completedAnnihilate i (completedBasisState n) =
      (fermionSign i n : ℂ) • completedBasisState (removeOccupation i n) := by
  rw [completedAnnihilate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  simp [completedBasisState, Common.completedCoordinateProjection_basisState, hi, removeOccupation]

/-! ## Compatibility with the algebraic core and adjoints -/

/-- Completed creation agrees with algebraic creation on every finite-support vector. -/
theorem completedCreate_comp_algebraicToCompleted (i : Mode) :
    (completedCreate i).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (create i) := by
  apply Common.linearMap_ext_basisState
  intro n
  change completedCreate i (algebraicToCompleted (basisState n)) =
    algebraicToCompleted (create i (basisState n))
  rw [algebraicToCompleted_basisState' n]
  by_cases hi : i ∈ n
  · simp [create_basisState_of_mem hi, completedCreate_basisState_of_mem hi]
  · simp only [create_basisState_of_not_mem hi, completedCreate_basisState_of_not_mem hi,
      map_smul, algebraicToCompleted_basisState']

/-- Completed annihilation agrees with algebraic annihilation on every finite-support vector. -/
theorem completedAnnihilate_comp_algebraicToCompleted (i : Mode) :
    (completedAnnihilate i).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (annihilate i) := by
  apply Common.linearMap_ext_basisState
  intro n
  change completedAnnihilate i (algebraicToCompleted (basisState n)) =
    algebraicToCompleted (annihilate i (basisState n))
  rw [algebraicToCompleted_basisState' n]
  by_cases hi : i ∈ n
  · simp only [annihilate_basisState_of_mem hi, completedAnnihilate_basisState_of_mem hi,
      map_smul, algebraicToCompleted_basisState']
  · simp [annihilate_basisState_of_not_mem hi, completedAnnihilate_basisState_of_not_mem hi]

/-- Completed creation and annihilation are Hilbert adjoints for arbitrary mode types. -/
@[simp]
theorem star_completedCreate (i : Mode) : star (completedCreate i) = completedAnnihilate i := by
  apply Common.continuousLinearMap_ext_completedBasis
  intro n
  ext m
  change (star (completedCreate i) (completedBasisState n)) m =
    (completedAnnihilate i (completedBasisState n)) m
  rw [← inner_completedBasisState_left, ← inner_completedBasisState_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  have hcore (T : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode)
      (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode)
      (h : T.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp A)
      (p q : Occupation Mode) :
      inner ℂ (completedBasisState p) (T (completedBasisState q)) =
        Common.matrixCoeff A p q := by
    have hq := congrArg (fun f : OccupationFock Mode →ₗ[ℂ] CompletedFockSpace Mode =>
      f (basisState q)) h
    simp only [LinearMap.comp_apply, algebraicToCompleted_basisState'] at hq
    change T (completedBasisState q) = algebraicToCompleted (A (basisState q)) at hq
    rw [hq, inner_completedBasisState_left]
    rfl
  rw [hcore _ _ (completedCreate_comp_algebraicToCompleted i),
    hcore _ _ (completedAnnihilate_comp_algebraicToCompleted i)]
  exact star_matrixCoeff_create_eq_matrixCoeff_annihilate i m n

end
end Fermionic
end SecondQuantization
