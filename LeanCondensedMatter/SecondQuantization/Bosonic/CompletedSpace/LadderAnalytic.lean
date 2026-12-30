import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Ladder
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.DiagonalAnalytic
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option linter.style.header false

/-!
# Analytic properties of completed bosonic ladder operators

The completed creation and annihilation operators are densely defined mutual adjoints on their
maximal weighted-shift domains. Consequently both operators are closed.

The bounded coordinate shift and the real diagonal weight give formal adjointness.
Testing on occupation vectors identifies the creation adjoint; closedness of the weighted shift
then gives the reverse adjoint identity (cf. Robinson, arXiv:1204.0712, pp. 2–3).
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- The completed creation operator is densely defined. -/
theorem completedCreate_denseDomain (i : Mode) :
    Dense (((completedCreate i).domain : Submodule ℂ (CompletedFockSpace Mode)) :
      Set (CompletedFockSpace Mode)) :=
  Common.completedDiagonalOperator_denseDomain
    (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))

/-- The completed annihilation operator is densely defined. -/
theorem completedAnnihilate_denseDomain (i : Mode) :
    Dense (((completedAnnihilate i).domain : Submodule ℂ (CompletedFockSpace Mode)) :
      Set (CompletedFockSpace Mode)) :=
  Common.completedDiagonalOperator_denseDomain
    (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ))

/-- Completed creation and annihilation are formal adjoints on their maximal weighted domains. -/
theorem completedCreate_isFormalAdjoint_completedAnnihilate (i : Mode) :
    (completedCreate i).IsFormalAdjoint (completedAnnihilate i) := by
  intro x y
  let w := fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ)
  let J := (Common.completedCoordinateEmbedding
    (createOccupation i) (createOccupation_injective i)).toContinuousLinearMap
  let z := Common.completedCoordinatePullback
    (createOccupation i) (createOccupation_injective i) (y : CompletedFockSpace Mode)
  have hcoord : (fun n => w n * z n) = (fun n => completedAnnihilate i y n) := by
    funext n
    rw [completedAnnihilate_apply]
    exact congrArg (w n * ·) (Common.completedCoordinatePullback_apply _ _ _ n)
  have hz : z ∈ Common.completedDiagonalDomain w :=
    (Common.mem_completedDiagonalDomain_iff _ _).2 (hcoord.symm ▸ lp.memℓp (completedAnnihilate i y))
  have he : Common.completedDiagonalOperator w ⟨z, hz⟩ = completedAnnihilate i y :=
    lp.ext hcoord
  change inner ℂ (J (Common.completedDiagonalOperator w x)) (y : CompletedFockSpace Mode) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← he]
  exact Common.completedDiagonalOperator_isFormalAdjoint_self w (fun _ => by simp [w]) x ⟨z, hz⟩

private theorem completedCreate_adjoint_apply
    (i : Mode) (y : (completedCreate i).adjoint.domain) (n : Occupation Mode) :
    (completedCreate i).adjoint y n =
      (Real.sqrt (n i + 1 : ℝ) : ℂ) *
        (y : CompletedFockSpace Mode) (createOccupation i n) := by
  have h := ((completedCreate i).adjoint_isFormalAdjoint (completedCreate_denseDomain i)).symm
    (⟨Common.completedBasisState n, Common.completedBasisState_mem_completedDiagonalDomain _ n⟩ :
      (completedCreate i).domain) y
  rw [completedCreate_basisState i n] at h
  simpa only [inner_smul_left, Common.inner_completedBasisState_left,
    Complex.conj_ofReal] using h.symm

private theorem completedCreate_adjoint_domain_le_annihilateDomain (i : Mode) :
    (completedCreate i).adjoint.domain ≤ completedAnnihilateDomain i := by
  intro y hy
  rw [Common.mem_completedDiagonalDomain_iff]
  let yAdj : (completedCreate i).adjoint.domain := ⟨y, hy⟩
  refine (Common.memℓp_iff_comp_of_vanishes_off_range (by norm_num) (by norm_num)
    (createOccupation_injective i) (fun n hn => ?_)).2 ?_
  · have hn0 : n i = 0 := by
      by_contra h
      exact hn ⟨_, createOccupation_removeOccupation_of_pos h⟩
    simp [hn0]
  · convert lp.memℓp ((completedCreate i).adjoint yAdj) using 1
    funext n
    rw [Function.comp_apply, completedCreate_adjoint_apply, createOccupation_apply_same,
      Nat.cast_add_one]

/-- The adjoint of completed creation is exactly completed annihilation. -/
theorem completedCreate_adjoint_eq_completedAnnihilate (i : Mode) :
    (completedCreate i).adjoint = completedAnnihilate i := by
  have h := (completedCreate_isFormalAdjoint_completedAnnihilate i).le_adjoint
    (completedCreate_denseDomain i)
  exact (LinearPMap.eq_of_le_of_domain_eq h
    (le_antisymm h.1 (completedCreate_adjoint_domain_le_annihilateDomain i))).symm

/-- Adjoint involutivity for the closed creation operator gives the reverse adjoint identity. -/
theorem completedAnnihilate_adjoint_eq_completedCreate (i : Mode) :
    (completedAnnihilate i).adjoint = completedCreate i := by
  rw [← completedCreate_adjoint_eq_completedAnnihilate]
  refine (completedCreate i).adjoint_adjoint_eq_of_isClosed (completedCreate_denseDomain i) ?_
  let w := fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ)
  let J := Common.completedCoordinateEmbedding (createOccupation i) (createOccupation_injective i)
  have hiso := (isometry_id (α := CompletedFockSpace Mode)).prodMap J.isometry
  change IsClosed ((completedCreate i).graph : Set (CompletedFockSpace Mode × CompletedFockSpace Mode))
  convert hiso.isClosedEmbedding.isClosedMap _ (Common.completedDiagonalOperator_isClosed w) using 1
  ext z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := ((completedCreate i).mem_graph_iff').1 hz
    exact ⟨_, (Common.completedDiagonalOperator w).mem_graph x, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := ((Common.completedDiagonalOperator w).mem_graph_iff').1 hy
    exact (completedCreate i).mem_graph x

end
end Bosonic
end SecondQuantization
