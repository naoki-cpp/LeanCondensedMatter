import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Ladder
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.DiagonalAnalytic
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option linter.style.header false

/-!
# Analytic properties of completed bosonic ladder operators

The completed creation and annihilation operators are densely defined mutual adjoints on their
maximal weighted-shift domains. Consequently both operators are closed.

The bounded coordinate shift and the real diagonal weight give formal adjointness.
Testing the adjoints on occupation vectors recovers both maximal domains
(cf. Robinson, arXiv:1204.0712, pp. 2–3).
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- The completed creation operator is densely defined. -/
theorem completedCreate_denseDomain (i : Mode) :
    Dense (((completedCreate i).domain : Submodule ℂ (CompletedFockSpace Mode)) :
      Set (CompletedFockSpace Mode)) := by
  change Dense ((completedCreateDomain i : Submodule ℂ (CompletedFockSpace Mode)) :
    Set (CompletedFockSpace Mode))
  exact Common.completedDiagonalOperator_denseDomain
    (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))

/-- The completed annihilation operator is densely defined. -/
theorem completedAnnihilate_denseDomain (i : Mode) :
    Dense (((completedAnnihilate i).domain : Submodule ℂ (CompletedFockSpace Mode)) :
      Set (CompletedFockSpace Mode)) := by
  change Dense ((completedAnnihilateDomain i : Submodule ℂ (CompletedFockSpace Mode)) :
    Set (CompletedFockSpace Mode))
  exact Common.completedDiagonalOperator_denseDomain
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
    (⟨completedBasisState n, completedBasisState_mem_completedCreateDomain i n⟩ :
      (completedCreate i).domain) y
  rw [completedCreate_basisState i n (completedBasisState_mem_completedCreateDomain i n)] at h
  simpa only [inner_smul_left, completedBasisState, Common.inner_completedBasisState_left,
    Complex.conj_ofReal] using h.symm

private theorem completedCreate_adjoint_domain_le_annihilateDomain (i : Mode) :
    (completedCreate i).adjoint.domain ≤ completedAnnihilateDomain i := by
  intro y hy
  rw [Common.mem_completedDiagonalDomain_iff]
  let yAdj : (completedCreate i).adjoint.domain := ⟨y, hy⟩
  have hmem :=
    lp.memℓp
      (Common.completedCoordinateEmbedding
        (createOccupation i) (createOccupation_injective i)
        ((completedCreate i).adjoint yAdj))
  convert hmem using 1
  funext n
  rw [Common.completedCoordinateEmbedding_apply]
  by_cases hni : n i = 0
  · rw [hni]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    rw [Function.extend_apply']
    · rfl
    · exact not_mem_range_createOccupation_of_zero hni
  · obtain ⟨m, rfl⟩ : n ∈ Set.range (createOccupation i) :=
      ⟨_, createOccupation_removeOccupation_of_pos hni⟩
    rw [(createOccupation_injective i).extend_apply,
      completedCreate_adjoint_apply, createOccupation_apply_same, Nat.cast_add_one]

/-- The adjoint of completed creation is exactly completed annihilation. -/
theorem completedCreate_adjoint_eq_completedAnnihilate (i : Mode) :
    (completedCreate i).adjoint = completedAnnihilate i := by
  have h := (completedCreate_isFormalAdjoint_completedAnnihilate i).le_adjoint
    (completedCreate_denseDomain i)
  exact (LinearPMap.eq_of_le_of_domain_eq h
    (le_antisymm h.1 (completedCreate_adjoint_domain_le_annihilateDomain i))).symm

/-- The adjoint of completed annihilation is completed creation.
The raised occupation vectors test the entire creation weight. -/
theorem completedAnnihilate_adjoint_eq_completedCreate (i : Mode) :
    (completedAnnihilate i).adjoint = completedCreate i := by
  have h := (completedCreate_isFormalAdjoint_completedAnnihilate i).symm.le_adjoint
    (completedAnnihilate_denseDomain i)
  refine (LinearPMap.eq_of_le_of_domain_eq h (le_antisymm h.1 ?_)).symm
  intro y hy
  let z : (completedAnnihilate i).adjoint.domain := ⟨y, hy⟩
  change y ∈ completedCreateDomain i
  rw [Common.mem_completedDiagonalDomain_iff]
  convert lp.memℓp (Common.completedCoordinatePullback
    (createOccupation i) (createOccupation_injective i) ((completedAnnihilate i).adjoint z)) using 1
  funext n
  rw [Common.completedCoordinatePullback_apply]
  have hm := completedBasisState_mem_completedAnnihilateDomain i (createOccupation i n)
  have ha := ((completedAnnihilate i).adjoint_isFormalAdjoint (completedAnnihilate_denseDomain i)).symm
    (⟨completedBasisState (createOccupation i n), hm⟩ : (completedAnnihilate i).domain) z
  rw [completedAnnihilate_basisState i _ hm, createOccupation_apply_same,
    removeOccupation_createOccupation] at ha
  simpa only [inner_smul_left, completedBasisState, Common.inner_completedBasisState_left,
    Complex.conj_ofReal, Nat.cast_add_one] using ha

/-- Completed bosonic creation is closed on its maximal weighted-shift domain. -/
theorem completedCreate_isClosed (i : Mode) :
    (completedCreate i).IsClosed := by
  rw [← completedAnnihilate_adjoint_eq_completedCreate i]
  exact LinearPMap.adjoint_isClosed (completedAnnihilate_denseDomain i)

/-- Completed bosonic annihilation is closed on its maximal weighted-shift domain. -/
theorem completedAnnihilate_isClosed (i : Mode) :
    (completedAnnihilate i).IsClosed := by
  rw [← completedCreate_adjoint_eq_completedAnnihilate i]
  exact LinearPMap.adjoint_isClosed (completedCreate_denseDomain i)

end
end Bosonic
end SecondQuantization
