import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Canonical anticommutation relations on completed fermionic Fock space

The completed creation and annihilation operators are bounded continuous linear maps. This file
lifts the algebraic canonical anticommutation relations to the `ℓ²` completion. Rather than repeat
the occupation-coordinate sign calculation, the proof uses agreement with the algebraic ladder
operators on the finite-support core together with density of that core and continuity.
These are the orthonormal-mode CAR of Dereziński, *Introduction to Representations of the
CCR and CAR*, §5.7, Theorem 17(2). The bounded-extension argument is specific to bounded
operators; it makes no assertion about products of unbounded bosonic ladders.
-/

namespace SecondQuantization
namespace Fermionic

open Common (algebraicToCompleted)

noncomputable section

variable {Mode : Type*}

private theorem completedAnticomm_of_core
    {A B C : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode}
    {T U V : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode}
    (hT : T.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp A)
    (hU : U.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp B)
    (hCAR : ScalarExchange.qCommutator (-1 : ℂ) A B = C)
    (hV : ∀ x, algebraicToCompleted (C x) = V (algebraicToCompleted x)) :
    ScalarExchange.qCommutator (-1 : ℂ) T U = V := by
  apply Common.continuousLinearMap_ext_algebraicCore
  intro x
  exact (ScalarExchange.qCommutator_apply_intertwiner (-1 : ℂ) algebraicToCompleted hT hU x).trans
    (by rw [hCAR]; exact hV x)

variable [LinearOrder Mode]

/-- Completed creation operators anticommute. -/
theorem completedAnticomm_create_create (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (completedCreate i) (completedCreate j) = 0 := by
  refine completedAnticomm_of_core (completedCreate_comp_algebraicToCompleted i)
    (completedCreate_comp_algebraicToCompleted j) (anticomm_create_create i j) ?_
  intro x
  simp

/-- Completed annihilation operators anticommute. -/
theorem completedAnticomm_annihilate_annihilate (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (completedAnnihilate i) (completedAnnihilate j) = 0 := by
  refine completedAnticomm_of_core (completedAnnihilate_comp_algebraicToCompleted i)
    (completedAnnihilate_comp_algebraicToCompleted j) (anticomm_annihilate_annihilate i j) ?_
  intro x
  simp

/-- The mixed completed CAR: `{aᵢ, aⱼ†} = δᵢⱼ I`. -/
theorem completedAnticomm_annihilate_create (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (completedAnnihilate i) (completedCreate j) =
      if i = j then ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) else 0 := by
  refine completedAnticomm_of_core (completedAnnihilate_comp_algebraicToCompleted i)
    (completedCreate_comp_algebraicToCompleted j) (anticomm_annihilate_create i j) ?_
  intro x
  by_cases hij : i = j <;> simp [hij]

/-- The bounded fermionic ladder operators on completed Fock space satisfy the CAR. -/
def completedExchangeAlgebra :
    Common.ExchangeAlgebra .fermion Mode (CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) where
  create := completedCreate
  annihilate := completedAnnihilate
  annihilate_create i j := by simpa using! completedAnticomm_annihilate_create i j
  annihilate_annihilate i j := by simpa using completedAnticomm_annihilate_annihilate i j
  create_create i j := by simpa using completedAnticomm_create_create i j

/-- The bounded one-mode occupation projection is exactly the completed
creation operator composed with annihilation. This identity is valid for
an arbitrary ordered mode type and does not require a finite Fock space. -/
theorem completedCreate_comp_completedAnnihilate_eq_numberOperator (i : Mode) :
    completedCreate i * completedAnnihilate i = completedNumberOperator i := by
  refine Common.completedHilbertBasis.ext_continuousLinearMap fun n => ?_
  simp only [Common.completedHilbertBasis_apply]
  rw [← Common.algebraicToCompleted_basisState]
  calc
    _ = algebraicToCompleted ((create i * annihilate i) (basisState n)) :=
      (congrArg (completedCreate i) (LinearMap.congr_fun (completedAnnihilate_comp_algebraicToCompleted i) _)).trans
        (LinearMap.congr_fun (completedCreate_comp_algebraicToCompleted i) _)
    _ = _ := by
      rw [create_comp_annihilate_eq_numberOperator, numberOperator_basisState,
        Common.algebraicToCompleted_basisState, completedNumberOperator_basisState]
      split <;> simp

end
end Fermionic
end SecondQuantization
