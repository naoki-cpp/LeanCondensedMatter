import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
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

open Common (algebraicToCompleted completedBasisState)

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

private noncomputable def completedSignedToggle (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  (Common.completedPhaseMultiplier
      (fun n : Occupation Mode => (fermionSign i (toggleOccupation i n) : ℂ))
      (fun _ => by simp [fermionSign])).toContinuousLinearMap *
    Common.completedCoordinatePullback (toggleOccupation i) (toggleOccupation_involutive i).injective

open scoped Classical in
private theorem completedCoordinateProjection_mul_signedToggle_apply (P : Occupation Mode → Prop)
    (i : Mode) (ψ : CompletedFockSpace Mode) (n : Occupation Mode) :
    (Common.completedCoordinateProjection P * completedSignedToggle i) ψ n =
      if P n then (fermionSign i (toggleOccupation i n) : ℂ) * ψ (toggleOccupation i n) else 0 := by
  simp [completedSignedToggle, ContinuousLinearMap.mul_def]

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
  rw [completedCreate, completedCoordinateProjection_mul_signedToggle_apply]
  split_ifs <;> rfl

@[simp]
theorem completedAnnihilate_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedAnnihilate i ψ n =
      if i ∉ n then (fermionSign i (toggleOccupation i n) : ℂ) * ψ (toggleOccupation i n) else 0 := by
  classical
  rw [completedAnnihilate, completedCoordinateProjection_mul_signedToggle_apply]
  split_ifs <;> rfl

open scoped Classical in
private theorem completedCoordinateProjection_mul_signedToggle_basisState
    (P : Occupation Mode → Prop) (i : Mode) (n : Occupation Mode) :
    (Common.completedCoordinateProjection P * completedSignedToggle i) (completedBasisState n) =
      if P (toggleOccupation i n) then
        (fermionSign i n : ℂ) • completedBasisState (toggleOccupation i n) else 0 := by
  have hpull := Common.completedCoordinatePullback_basisState_of_image
    (toggleOccupation i) (toggleOccupation_involutive i).injective (toggleOccupation i n)
  rw [toggleOccupation_involutive i n] at hpull
  simp only [completedSignedToggle, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hpull, LinearIsometry.coe_toContinuousLinearMap, Common.completedPhaseMultiplier_basisState,
    toggleOccupation_involutive i n, map_smul,
    Common.completedCoordinateProjection_basisState, smul_ite, smul_zero]

/-- Insertion on the completed basis, with Pauli exclusion at occupied input modes. -/
@[simp]
theorem completedCreate_basisState (i : Mode) (n : Occupation Mode) :
    completedCreate i (completedBasisState n) =
      if i ∈ n then 0 else (fermionSign i n : ℂ) • completedBasisState (insertOccupation i n) := by
  rw [completedCreate, completedCoordinateProjection_mul_signedToggle_basisState]
  simp only [mem_toggleOccupation, ite_not]
  by_cases hi : i ∈ n <;> simp [hi]

/-- Removal on the completed basis, with empty input modes contributing zero. -/
@[simp]
theorem completedAnnihilate_basisState (i : Mode) (n : Occupation Mode) :
    completedAnnihilate i (completedBasisState n) =
      if i ∈ n then (fermionSign i n : ℂ) • completedBasisState (removeOccupation i n) else 0 := by
  rw [completedAnnihilate, completedCoordinateProjection_mul_signedToggle_basisState]
  simp only [mem_toggleOccupation, not_not]
  by_cases hi : i ∈ n <;> simp [hi]

/-! ## Compatibility with the algebraic core and adjoints -/

/-- Completed creation agrees with algebraic creation on every finite-support vector. -/
theorem completedCreate_comp_algebraicToCompleted (i : Mode) :
    (completedCreate i).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (create i) := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    create_basisState_eq, map_smul, Common.algebraicToCompleted_basisState]
  by_cases hi : i ∈ n <;> simp [hi]

/-- Completed annihilation agrees with algebraic annihilation on every finite-support vector. -/
theorem completedAnnihilate_comp_algebraicToCompleted (i : Mode) :
    (completedAnnihilate i).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (annihilate i) := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    annihilate_basisState_eq, map_smul, Common.algebraicToCompleted_basisState]
  by_cases hi : i ∈ n <;> simp [hi]

/-- Completed creation and annihilation are Hilbert adjoints for arbitrary mode types. -/
@[simp]
theorem star_completedCreate (i : Mode) : star (completedCreate i) = completedAnnihilate i := by
  refine Common.completedHilbertBasis.ext_continuousLinearMap fun n => ?_
  simp only [Common.completedHilbertBasis_apply]
  ext m
  change (star (completedCreate i) (completedBasisState n)) m =
    (completedAnnihilate i (completedBasisState n)) m
  rw [← Common.inner_completedBasisState_left, ← Common.inner_completedBasisState_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm]
  have hcore (T : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode)
      (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode)
      (h : T.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp A)
      (p q : Occupation Mode) :
      inner ℂ (completedBasisState p) (T (completedBasisState q)) =
        Common.matrixCoeff A p q := by
    rw [Common.inner_completedBasisState_left, ← Common.algebraicToCompleted_basisState]
    exact congrArg (fun v : CompletedFockSpace Mode => v p)
      (LinearMap.congr_fun h (basisState q))
  rw [hcore _ _ (completedCreate_comp_algebraicToCompleted i),
    hcore _ _ (completedAnnihilate_comp_algebraicToCompleted i)]
  exact star_matrixCoeff_create_eq_matrixCoeff_annihilate i m n

end
end Fermionic
end SecondQuantization
