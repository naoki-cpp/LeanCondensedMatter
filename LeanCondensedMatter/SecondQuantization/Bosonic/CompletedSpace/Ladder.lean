import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateIsometry

set_option linter.style.header false

/-!
# Bosonic ladder operators on completed Fock space

Bosonic creation and annihilation are unbounded on the completed occupation representation.  Their
natural domains are weighted `ℓ²` spaces:

- `aᵢ†`: `√(nᵢ + 1) ψₙ ∈ ℓ²`;
- `aᵢ`: `√nᵢ ψₙ ∈ ℓ²`.

The completed operators are therefore represented as `LinearPMap`s.  Creation first multiplies by
its square-root occupation weight and then extends the resulting coefficient sequence along the
injective occupation shift `n ↦ n + eᵢ`.  Annihilation multiplies by `√nᵢ` and then pulls the
sequence back along the same injection.

Both operators agree with the algebraic bosonic ladder operators on the finite-support core.
-/

namespace SecondQuantization
namespace Bosonic

open scoped ENNReal

open Common (algebraicToCompleted completedBasisState)

noncomputable section

variable {Mode : Type*}

/-- Natural maximal weighted `ℓ²` domain of completed bosonic creation at mode `i`. -/
noncomputable abbrev completedCreateDomain (i : Mode) :
    Submodule ℂ (CompletedFockSpace Mode) :=
  Common.completedDiagonalDomain
    (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))

/-- Natural maximal weighted `ℓ²` domain of completed bosonic annihilation at mode `i`. -/
noncomputable abbrev completedAnnihilateDomain (i : Mode) :
    Submodule ℂ (CompletedFockSpace Mode) :=
  Common.completedDiagonalDomain
    (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ))

/-- For a single mode, creation and annihilation have the same maximal
domain (Robinson, arXiv:1204.0712, Theorem 1). This says nothing about a
common domain for *all* modes or about the domains of their products. -/
theorem completedCreateDomain_eq_completedAnnihilateDomain (i : Mode) :
    completedCreateDomain i = completedAnnihilateDomain i := by
  apply Submodule.ext
  intro ψ
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hψ := (lp.memℓp ψ).summable hp
  rw [Common.mem_completedDiagonalDomain_iff, Common.mem_completedDiagonalDomain_iff,
    memℓp_gen_iff hp, memℓp_gen_iff hp]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hψ
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofNat, Real.rpow_two, mul_pow,
    Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) zero_le_one),
    Real.sq_sqrt (Nat.cast_nonneg _), add_mul, one_mul]
  exact ⟨fun h => by simpa only [add_sub_cancel_right] using h.sub hψ, fun h => h.add hψ⟩

/-- Completed bosonic creation on its maximal weighted `ℓ²` domain. -/
noncomputable def completedCreate (i : Mode) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode where
  domain := completedCreateDomain i
  toFun :=
    (Common.completedCoordinateEmbedding
        (createOccupation i) (createOccupation_injective i)).toLinearMap.comp
      (Common.completedDiagonalOperator
        (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))).toFun

/-- Completed bosonic annihilation on its maximal weighted `ℓ²` domain. -/
noncomputable def completedAnnihilate (i : Mode) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode where
  domain := completedAnnihilateDomain i
  toFun :=
    (Common.completedCoordinatePullback
        (createOccupation i) (createOccupation_injective i)).toLinearMap.comp
      (Common.completedDiagonalOperator
        (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ))).toFun

/-- Coordinate action of completed bosonic creation.  A configuration with no particle in
mode `i` has no predecessor; otherwise the coefficient is shifted down by one occupation and
multiplied by the usual square-root factor. -/
@[simp]
theorem completedCreate_apply (i : Mode) (ψ : (completedCreate i).domain)
    (n : Occupation Mode) :
    completedCreate i ψ n =
      if n i = 0 then 0
      else (Real.sqrt (n i : ℝ) : ℂ) *
        (ψ : CompletedFockSpace Mode) (removeOccupation i n) := by
  classical
  change
    Common.completedCoordinateEmbedding
        (createOccupation i) (createOccupation_injective i)
        (Common.completedDiagonalOperator
          (fun m : Occupation Mode => (Real.sqrt (m i + 1 : ℝ) : ℂ)) ψ) n =
      _
  rw [Common.completedCoordinateEmbedding_apply]
  by_cases hni : n i = 0
  · rw [ite_eq_left hni, Function.extend_apply']
    · rfl
    · exact not_mem_range_createOccupation_of_zero hni
  · rw [ite_eq_right hni]
    have hrepr := createOccupation_removeOccupation_of_pos hni
    have hcoord : (removeOccupation i n) i + 1 = n i := by
      rw [removeOccupation_apply_same]; omega
    have hcoord_real : ((removeOccupation i n) i : ℝ) + 1 = (n i : ℝ) := by
      exact_mod_cast hcoord
    conv_lhs => rw [← hrepr]
    rw [(createOccupation_injective i).extend_apply]
    change
      (Real.sqrt ((removeOccupation i n) i + 1 : ℝ) : ℂ) *
          (ψ : CompletedFockSpace Mode) (removeOccupation i n) =
        (Real.sqrt (n i : ℝ) : ℂ) *
          (ψ : CompletedFockSpace Mode) (removeOccupation i n)
    rw [hcoord_real]

/-- Coordinate action of completed bosonic annihilation. -/
@[simp]
theorem completedAnnihilate_apply (i : Mode) (ψ : (completedAnnihilate i).domain)
    (n : Occupation Mode) :
    completedAnnihilate i ψ n =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) *
        (ψ : CompletedFockSpace Mode) (createOccupation i n) := by
  change
    Common.completedCoordinatePullback
        (createOccupation i) (createOccupation_injective i)
        (Common.completedDiagonalOperator
          (fun m : Occupation Mode => (Real.sqrt (m i : ℝ) : ℂ)) ψ) n =
      _
  rw [Common.completedCoordinatePullback_apply]
  change
    (Real.sqrt ((createOccupation i n) i : ℝ) : ℂ) *
        (ψ : CompletedFockSpace Mode) (createOccupation i n) =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) *
        (ψ : CompletedFockSpace Mode) (createOccupation i n)
  rw [createOccupation_apply_same, Nat.cast_add, Nat.cast_one]

/-- Every occupation-basis vector belongs to the completed creation domain. -/
theorem completedBasisState_mem_completedCreateDomain (i : Mode) (n : Occupation Mode) :
    completedBasisState n ∈ completedCreateDomain i := by
  exact Common.completedBasisState_mem_completedDiagonalDomain
    (fun m : Occupation Mode => (Real.sqrt (m i + 1 : ℝ) : ℂ)) n

/-- Every occupation-basis vector belongs to the completed annihilation domain. -/
theorem completedBasisState_mem_completedAnnihilateDomain (i : Mode) (n : Occupation Mode) :
    completedBasisState n ∈ completedAnnihilateDomain i := by
  exact Common.completedBasisState_mem_completedDiagonalDomain
    (fun m : Occupation Mode => (Real.sqrt (m i : ℝ) : ℂ)) n

/-- Occupation-basis action of completed bosonic creation. -/
@[simp]
theorem completedCreate_basisState (i : Mode) (n : Occupation Mode)
    (h : completedBasisState n ∈ (completedCreate i).domain) :
    completedCreate i ⟨completedBasisState n, h⟩ =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) •
        completedBasisState (createOccupation i n) := by
  change
    Common.completedCoordinateEmbedding
        (createOccupation i) (createOccupation_injective i)
        (Common.completedDiagonalOperator
          (fun m : Occupation Mode => (Real.sqrt (m i + 1 : ℝ) : ℂ))
          ⟨completedBasisState n, h⟩) =
      _
  simp only [Common.completedDiagonalOperator_basisState, map_smul]
  exact congrArg
    (fun z : CompletedFockSpace Mode =>
      (Real.sqrt (n i + 1 : ℝ) : ℂ) • z)
    (Common.completedCoordinateEmbedding_basisState
      (createOccupation i) (createOccupation_injective i) n)

/-- Occupation-basis action of completed bosonic annihilation. -/
@[simp]
theorem completedAnnihilate_basisState (i : Mode) (n : Occupation Mode)
    (h : completedBasisState n ∈ (completedAnnihilate i).domain) :
    completedAnnihilate i ⟨completedBasisState n, h⟩ =
      (Real.sqrt (n i : ℝ) : ℂ) •
        completedBasisState (removeOccupation i n) := by
  change
    Common.completedCoordinatePullback
        (createOccupation i) (createOccupation_injective i)
        (Common.completedDiagonalOperator
          (fun m : Occupation Mode => (Real.sqrt (m i : ℝ) : ℂ))
          ⟨completedBasisState n, h⟩) =
      _
  simp only [Common.completedDiagonalOperator_basisState, map_smul]
  by_cases hni : n i = 0
  · simp [hni]
  · simpa only [createOccupation_removeOccupation_of_pos hni] using
      congrArg
        (fun z : CompletedFockSpace Mode => (Real.sqrt (n i : ℝ) : ℂ) • z)
        (Common.completedCoordinatePullback_basisState_of_image
          (createOccupation i) (createOccupation_injective i) (removeOccupation i n))

private theorem core_basis (w : Occupation Mode → ℂ) (n : Occupation Mode) :
    Common.algebraicToCompletedDiagonalDomain w (basisState n) =
      ⟨completedBasisState n, Common.completedBasisState_mem_completedDiagonalDomain w n⟩ :=
  Subtype.ext (Common.algebraicToCompleted_basisState n)

/-- On the finite-support core, completed bosonic creation agrees with the algebraic creation
operator. -/
theorem completedCreate_comp_algebraicCore (i : Mode) :
    (completedCreate i).toFun.comp
        (Common.algebraicToCompletedDiagonalDomain
          (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))) =
      algebraicToCompleted.comp (create i) := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [LinearMap.comp_apply algebraicToCompleted, create_basisState_eq, map_smul]
  erw [Common.algebraicToCompleted_basisState, LinearMap.comp_apply, core_basis]
  exact completedCreate_basisState i n (completedBasisState_mem_completedCreateDomain i n)

/-- On the finite-support core, completed bosonic annihilation agrees with the algebraic
annihilation operator. -/
theorem completedAnnihilate_comp_algebraicCore (i : Mode) :
    (completedAnnihilate i).toFun.comp
        (Common.algebraicToCompletedDiagonalDomain
          (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ))) =
      algebraicToCompleted.comp (annihilate i) := by
  apply Common.linearMap_ext_basisState
  intro n
  rw [LinearMap.comp_apply algebraicToCompleted, annihilate_basisState_eq, map_smul]
  erw [Common.algebraicToCompleted_basisState, LinearMap.comp_apply, core_basis]
  exact completedAnnihilate_basisState i n (completedBasisState_mem_completedAnnihilateDomain i n)

end
end Bosonic
end SecondQuantization
