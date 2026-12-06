import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Diagonal
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Product domains for completed fermionic operators

The free Hamiltonian is an unbounded diagonal `LinearPMap`. This module proves invariance
of its maximal weighted `ℓ²` domain under the bounded ladder operators and defines
the corresponding operator products and free-energy commutator identities on the explicit domain.

For one fermionic mode `i`, creation and annihilation shift the occupation energy by the finite
scalar `ε i`.  The generic stability of weighted diagonal domains under a finite scalar shift is
owned by `Common.CompletedSpace.Diagonal`; this file combines it with the occupation toggle to prove
domain invariance of the free Hamiltonian under both bounded ladder operators.
-/

namespace SecondQuantization
namespace Fermionic

open scoped ENNReal

noncomputable section

variable {Mode : Type*}

section Toggle

variable [DecidableEq Mode]

/-- Removing an occupied mode lowers the free occupation energy by exactly that one-particle
energy. -/
theorem freeHamiltonianWeight_toggle_of_mem (ε : Mode → ℝ)
    {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    freeHamiltonianWeight ε n =
      freeHamiltonianWeight ε (toggleOccupation i n) + (ε i : ℂ) := by
  rw [toggleOccupation_of_mem h]
  have hE : fermionEnergy ε n = fermionEnergy ε (removeOccupation i n) + ε i :=
    (sub_eq_iff_eq_add.mp (fermionEnergy_removeOccupation_of_mem (ε := ε) h).symm)
  simpa [freeHamiltonianWeight] using congrArg (fun x : ℝ => (x : ℂ)) hE

/-- Adding an unoccupied mode raises the free occupation energy by exactly that one-particle
energy. -/
theorem freeHamiltonianWeight_toggle_of_not_mem (ε : Mode → ℝ)
    {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    freeHamiltonianWeight ε (toggleOccupation i n) =
      freeHamiltonianWeight ε n + (ε i : ℂ) := by
  rw [toggleOccupation_of_not_mem h]
  simpa [freeHamiltonianWeight] using
    congrArg (fun x : ℝ => (x : ℂ)) (fermionEnergy_insertOccupation_of_not_mem (ε := ε) h)

/-! A weighted toggle bound transfers maximal diagonal-domain membership.
The finite constant shift is handled by the Common diagonal-domain theorem. -/
private theorem mem_completedFreeHamiltonianDomain_of_toggle_bound
    (ε : Mode → ℝ) (i : Mode) (c : ℂ)
    {ψ φ : CompletedFockSpace Mode}
    (hψ : ψ ∈ completedFreeHamiltonianDomain ε)
    (hbound : ∀ n : Occupation Mode,
      ‖freeHamiltonianWeight ε n * φ n‖ ≤
        ‖(freeHamiltonianWeight ε (toggleOccupation i n) + c) *
          ψ (toggleOccupation i n)‖) :
    φ ∈ completedFreeHamiltonianDomain ε := by
  change ψ ∈ Common.completedDiagonalDomain (freeHamiltonianWeight ε) at hψ
  change φ ∈ Common.completedDiagonalDomain (freeHamiltonianWeight ε)
  rw [Common.mem_completedDiagonalDomain_iff]
  have hshift :=
    Common.mem_completedDiagonalDomain_add_const (freeHamiltonianWeight ε) c hψ
  have hout := lp.memℓp
    (Common.completedReindex (toggleOccupationEquiv i)
      (Common.completedDiagonalOperator
        (fun n => freeHamiltonianWeight ε n + c) ⟨ψ, hshift⟩))
  exact hout.mono' fun n => by
    rw [Common.completedReindex_apply, toggleOccupationEquiv_apply,
      Common.completedDiagonalOperator_apply]
    exact hbound n

end Toggle

variable [LinearOrder Mode]

/-- Bounded fermionic creation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedCreate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ completedFreeHamiltonianDomain ε) :
    completedCreate i ψ ∈ completedFreeHamiltonianDomain ε := by
  apply mem_completedFreeHamiltonianDomain_of_toggle_bound ε i (ε i : ℂ) hψ
  intro n
  by_cases h : i ∈ n
  · rw [completedCreate_apply, ite_eq_left h,
      freeHamiltonianWeight_toggle_of_mem ε h]
    simp [norm_fermionPhase]
  · simp only [completedCreate_apply, ite_eq_right h, mul_zero, norm_zero, norm_mul]
    positivity

/-- Bounded fermionic annihilation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedAnnihilate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ completedFreeHamiltonianDomain ε) :
    completedAnnihilate i ψ ∈ completedFreeHamiltonianDomain ε := by
  apply mem_completedFreeHamiltonianDomain_of_toggle_bound ε i (-(ε i : ℂ)) hψ
  intro n
  by_cases h : i ∈ n
  · simp only [completedAnnihilate_apply, ite_eq_left h, mul_zero, norm_zero, norm_mul]
    positivity
  · rw [completedAnnihilate_apply, ite_eq_right h]
    rw [freeHamiltonianWeight_toggle_of_not_mem ε h]
    simpa [norm_mul, norm_fermionPhase]

/-- The product `H a†` as an honest linear map on `Dom(H)`. -/
noncomputable def completedFreeHamiltonianAfterCreate (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianDomain ε →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedFreeHamiltonian ε).toFun.comp <|
    (completedCreate i).toLinearMap.restrict
      (p := completedFreeHamiltonianDomain ε) (q := completedFreeHamiltonianDomain ε)
      (fun _ hψ => completedCreate_mem_completedFreeHamiltonianDomain ε i hψ)

/-- The product `a† H` as an honest linear map on `Dom(H)`. -/
noncomputable def completedCreateAfterFreeHamiltonian (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianDomain ε →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedCreate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun

/-- The product `H a` as an honest linear map on `Dom(H)`. -/
noncomputable def completedFreeHamiltonianAfterAnnihilate (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianDomain ε →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedFreeHamiltonian ε).toFun.comp <|
    (completedAnnihilate i).toLinearMap.restrict
      (p := completedFreeHamiltonianDomain ε) (q := completedFreeHamiltonianDomain ε)
      (fun _ hψ => completedAnnihilate_mem_completedFreeHamiltonianDomain ε i hψ)

/-- The product `a H` as an honest linear map on `Dom(H)`. -/
noncomputable def completedAnnihilateAfterFreeHamiltonian (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianDomain ε →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedAnnihilate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun


/-! ## Free-Hamiltonian ladder commutators -/

/-- The completed free-Hamiltonian creation commutator as an identity of linear maps on `Dom(H)`. -/
theorem completedFreeHamiltonian_create_commutator (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianAfterCreate ε i - completedCreateAfterFreeHamiltonian ε i =
      (ε i : ℂ) • ((completedCreate i).toLinearMap.comp (completedFreeHamiltonianDomain ε).subtype) := by
  apply LinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  change
    freeHamiltonianWeight ε n *
        completedCreate i (ψ : CompletedFockSpace Mode) n -
      completedCreate i ((completedFreeHamiltonian ε).toFun ψ) n =
      (ε i : ℂ) * completedCreate i (ψ : CompletedFockSpace Mode) n
  have hH (m : Occupation Mode) :
      (completedFreeHamiltonian ε).toFun ψ m =
        freeHamiltonianWeight ε m * (ψ : CompletedFockSpace Mode) m := by
    rfl
  rw [completedCreate_apply, completedCreate_apply]
  by_cases h : i ∈ n
  · simp only [ite_eq_left h]
    rw [hH, freeHamiltonianWeight_toggle_of_mem ε h]
    ring
  · simp [h]

/-- The completed free-Hamiltonian annihilation commutator as an identity of linear maps on
`Dom(H)`. -/
theorem completedFreeHamiltonian_annihilate_commutator (ε : Mode → ℝ) (i : Mode) :
    completedFreeHamiltonianAfterAnnihilate ε i - completedAnnihilateAfterFreeHamiltonian ε i =
      (-(ε i : ℂ)) • ((completedAnnihilate i).toLinearMap.comp (completedFreeHamiltonianDomain ε).subtype) := by
  apply LinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  change
    freeHamiltonianWeight ε n *
        completedAnnihilate i (ψ : CompletedFockSpace Mode) n -
      completedAnnihilate i ((completedFreeHamiltonian ε).toFun ψ) n =
      (-(ε i : ℂ)) * completedAnnihilate i (ψ : CompletedFockSpace Mode) n
  have hH (m : Occupation Mode) :
      (completedFreeHamiltonian ε).toFun ψ m =
        freeHamiltonianWeight ε m * (ψ : CompletedFockSpace Mode) m := by
    rfl
  rw [completedAnnihilate_apply, completedAnnihilate_apply]
  by_cases h : i ∈ n
  · simp [h]
  · simp only [ite_eq_right h]
    rw [hH, freeHamiltonianWeight_toggle_of_not_mem ε h]
    ring

end
end Fermionic
end SecondQuantization
