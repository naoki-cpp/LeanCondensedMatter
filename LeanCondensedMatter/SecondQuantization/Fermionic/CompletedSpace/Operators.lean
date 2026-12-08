import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option linter.style.header false

/-!
# Bounded operators on completed fermionic Fock space

This file specializes the statistics-independent completed-space coordinate isometries to fermionic
occupation toggles and signs, then uses them to construct the bounded creation and annihilation
operators. Both ladder maps are a unit-modulus fermionic phase times the occupation toggle,
restricted to the appropriate output sector. They extend the algebraic ladder operators on the
dense core and are mutual Hilbert adjoints.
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

/-- The fermionic sign, regarded as a complex phase for completed-space operators. -/
def fermionPhase (i : Mode) (n : Occupation Mode) : ℂ :=
  fermionSign i n

@[simp]
theorem norm_fermionPhase (i : Mode) (n : Occupation Mode) :
    ‖fermionPhase i n‖ = 1 := by
  simp [fermionPhase, fermionSign]

private noncomputable def completedSignedToggle (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  (Common.completedPhaseMultiplier
      (fun n : Occupation Mode => fermionPhase i (toggleOccupation i n))
      (fun n => norm_fermionPhase i (toggleOccupation i n))).toContinuousLinearMap *
    (Common.completedReindex (toggleOccupationEquiv i)).toContinuousLinearMap

private theorem completedSignedToggle_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedSignedToggle i ψ n =
      fermionPhase i (toggleOccupation i n) * ψ (toggleOccupation i n) := by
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
      if i ∈ n then fermionPhase i (toggleOccupation i n) * ψ (toggleOccupation i n) else 0 := by
  classical
  simp [completedCreate, ContinuousLinearMap.mul_def, completedSignedToggle_apply,
    Common.completedCoordinateProjection_apply]

@[simp]
theorem completedAnnihilate_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedAnnihilate i ψ n =
      if i ∈ n then 0 else fermionPhase i (toggleOccupation i n) * ψ (toggleOccupation i n) := by
  classical
  simp [completedAnnihilate, ContinuousLinearMap.mul_def, completedSignedToggle_apply,
    Common.completedCoordinateProjection_apply]

private theorem completedSignedToggle_basisState (i : Mode) (n : Occupation Mode) :
    completedSignedToggle i (completedBasisState n) =
      fermionPhase i n • completedBasisState (toggleOccupation i n) := by
  change
    Common.completedPhaseMultiplier
        (fun m : Occupation Mode => fermionPhase i (toggleOccupation i m))
        (fun m => norm_fermionPhase i (toggleOccupation i m))
        (Common.completedReindex (toggleOccupationEquiv i) (completedBasisState n)) =
      fermionPhase i n • completedBasisState (toggleOccupation i n)
  simp only [completedBasisState]
  rw [Common.completedReindex_basisState, toggleOccupationEquiv_symm]
  rw [Common.completedPhaseMultiplier_basisState, toggleOccupationEquiv_apply]
  rw [toggleOccupation_involutive]

@[simp]
theorem completedCreate_basisState_of_mem {i : Mode} {n : Occupation Mode} (hi : i ∈ n) :
    completedCreate i (completedBasisState n) = 0 := by
  rw [completedCreate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  change fermionPhase i n •
      Common.completedCoordinateProjection (fun m : Occupation Mode => i ∈ m)
        (Common.completedBasisState (toggleOccupation i n)) = 0
  rw [Common.completedCoordinateProjection_basisState]
  simp [hi, removeOccupation]

@[simp]
theorem completedCreate_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (hi : i ∉ n) :
    completedCreate i (completedBasisState n) =
      fermionPhase i n • completedBasisState (insertOccupation i n) := by
  rw [completedCreate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  change fermionPhase i n •
      Common.completedCoordinateProjection (fun m : Occupation Mode => i ∈ m)
        (Common.completedBasisState (toggleOccupation i n)) =
    fermionPhase i n • Common.completedBasisState (insertOccupation i n)
  rw [Common.completedCoordinateProjection_basisState]
  simp [hi, insertOccupation]

@[simp]
theorem completedAnnihilate_basisState_of_not_mem {i : Mode} {n : Occupation Mode} (hi : i ∉ n) :
    completedAnnihilate i (completedBasisState n) = 0 := by
  rw [completedAnnihilate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  change fermionPhase i n •
      Common.completedCoordinateProjection (fun m : Occupation Mode => i ∉ m)
        (Common.completedBasisState (toggleOccupation i n)) = 0
  rw [Common.completedCoordinateProjection_basisState]
  simp [hi, insertOccupation]

@[simp]
theorem completedAnnihilate_basisState_of_mem {i : Mode} {n : Occupation Mode} (hi : i ∈ n) :
    completedAnnihilate i (completedBasisState n) =
      fermionPhase i n • completedBasisState (removeOccupation i n) := by
  rw [completedAnnihilate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    completedSignedToggle_basisState, map_smul]
  change fermionPhase i n •
      Common.completedCoordinateProjection (fun m : Occupation Mode => i ∉ m)
        (Common.completedBasisState (toggleOccupation i n)) =
    fermionPhase i n • Common.completedBasisState (removeOccupation i n)
  rw [Common.completedCoordinateProjection_basisState]
  simp [hi, removeOccupation]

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
      map_smul, fermionPhase, algebraicToCompleted_basisState']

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
      map_smul, fermionPhase, algebraicToCompleted_basisState']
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
    have hb : algebraicToCompleted (basisState q) = completedBasisState q := by
      exact Common.algebraicToCompleted_basisState q
    simp only [LinearMap.comp_apply, hb] at hq
    change T (completedBasisState q) = algebraicToCompleted (A (basisState q)) at hq
    rw [hq, inner_completedBasisState_left]
    rfl
  rw [hcore _ _ (completedCreate_comp_algebraicToCompleted i),
    hcore _ _ (completedAnnihilate_comp_algebraicToCompleted i)]
  exact star_matrixCoeff_create_eq_matrixCoeff_annihilate i m n

end
end Fermionic
end SecondQuantization
