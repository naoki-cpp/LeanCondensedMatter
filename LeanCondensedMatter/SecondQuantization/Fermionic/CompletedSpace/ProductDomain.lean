import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Diagonal
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Product domains for completed fermionic operators

The bounded ladder operators preserve the free Hamiltonian's maximal weighted domain.
The general masked-coordinate shift theorem in Common supplies both domain invariance
and the commutator on that domain; only the fermionic occupation-energy shifts are specialized here.
-/

namespace SecondQuantization
namespace Fermionic

noncomputable section

variable {Mode : Type*}

section Toggle

variable [DecidableEq Mode]

private theorem freeHamiltonianWeight_toggle_of_mem (ε : Mode → ℝ)
    {i : Mode} {n : Occupation Mode} (h : i ∈ n) :
    freeHamiltonianWeight ε n =
      freeHamiltonianWeight ε (toggleOccupation i n) + (ε i : ℂ) := by
  simp only [toggleOccupation_of_mem h, freeHamiltonianWeight,
    fermionEnergy_removeOccupation_of_mem h, Complex.ofReal_sub, sub_add_cancel]

private theorem freeHamiltonianWeight_toggle_of_not_mem (ε : Mode → ℝ)
    {i : Mode} {n : Occupation Mode} (h : i ∉ n) :
    freeHamiltonianWeight ε n =
      freeHamiltonianWeight ε (toggleOccupation i n) + (-(ε i : ℂ)) := by
  have hrev := freeHamiltonianWeight_toggle_of_mem ε ((mem_toggleOccupation i n).mpr h)
  rw [toggleOccupation_involutive i] at hrev
  rw [hrev, add_neg_cancel_right]

end Toggle

variable [LinearOrder Mode]

private theorem completedAnnihilate_apply_mask (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedAnnihilate i ψ n =
      if i ∉ n then fermionPhase i (toggleOccupation i n) * ψ (toggleOccupation i n) else 0 := by
  by_cases h : i ∈ n <;> simp [completedAnnihilate_apply, h]

/-- Bounded fermionic creation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedCreate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ completedFreeHamiltonianDomain ε) :
    completedCreate i ψ ∈ completedFreeHamiltonianDomain ε :=
  Common.mem_completedDiagonalDomain_of_maskedReindex
    (freeHamiltonianWeight ε) (toggleOccupationEquiv i) (fun n => i ∈ n)
    (fun n => fermionPhase i (toggleOccupation i n)) (ε i : ℂ) (completedCreate i)
    (completedCreate_apply i) (fun _ h => freeHamiltonianWeight_toggle_of_mem ε h)
    (fun n => norm_fermionPhase i (toggleOccupation i n)) hψ

/-- Bounded fermionic annihilation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedAnnihilate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ completedFreeHamiltonianDomain ε) :
    completedAnnihilate i ψ ∈ completedFreeHamiltonianDomain ε :=
  Common.mem_completedDiagonalDomain_of_maskedReindex
    (freeHamiltonianWeight ε) (toggleOccupationEquiv i) (fun n => i ∉ n)
    (fun n => fermionPhase i (toggleOccupation i n)) (-(ε i : ℂ)) (completedAnnihilate i)
    (completedAnnihilate_apply_mask i) (fun _ h => freeHamiltonianWeight_toggle_of_not_mem ε h)
    (fun n => norm_fermionPhase i (toggleOccupation i n)) hψ

/-- The completed free-Hamiltonian creation commutator on its invariant domain. -/
theorem completedFreeHamiltonian_create_commutator (ε : Mode → ℝ) (i : Mode) :
    (completedFreeHamiltonian ε).toFun.comp
        ((completedCreate i).toLinearMap.restrict
          (p := (completedFreeHamiltonian ε).domain) (q := (completedFreeHamiltonian ε).domain)
          (fun _ hψ => completedCreate_mem_completedFreeHamiltonianDomain ε i hψ)) -
      (completedCreate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun =
      (ε i : ℂ) • ((completedCreate i).toLinearMap.comp ((completedFreeHamiltonian ε).domain).subtype) :=
  Common.completedDiagonalOperator_commutator_of_maskedReindex
    (freeHamiltonianWeight ε) (toggleOccupationEquiv i) (fun n => i ∈ n)
    (fun n => fermionPhase i (toggleOccupation i n)) (ε i : ℂ) (completedCreate i)
    (completedCreate_apply i) (fun _ h => freeHamiltonianWeight_toggle_of_mem ε h)
    (fun _ hψ => completedCreate_mem_completedFreeHamiltonianDomain ε i hψ)

/-- The completed free-Hamiltonian annihilation commutator on its invariant domain. -/
theorem completedFreeHamiltonian_annihilate_commutator (ε : Mode → ℝ) (i : Mode) :
    (completedFreeHamiltonian ε).toFun.comp
        ((completedAnnihilate i).toLinearMap.restrict
          (p := (completedFreeHamiltonian ε).domain) (q := (completedFreeHamiltonian ε).domain)
          (fun _ hψ => completedAnnihilate_mem_completedFreeHamiltonianDomain ε i hψ)) -
      (completedAnnihilate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun =
      (-(ε i : ℂ)) •
        ((completedAnnihilate i).toLinearMap.comp ((completedFreeHamiltonian ε).domain).subtype) :=
  Common.completedDiagonalOperator_commutator_of_maskedReindex
    (freeHamiltonianWeight ε) (toggleOccupationEquiv i) (fun n => i ∉ n)
    (fun n => fermionPhase i (toggleOccupation i n)) (-(ε i : ℂ)) (completedAnnihilate i)
    (completedAnnihilate_apply_mask i) (fun _ h => freeHamiltonianWeight_toggle_of_not_mem ε h)
    (fun _ hψ => completedAnnihilate_mem_completedFreeHamiltonianDomain ε i hψ)

end
end Fermionic
end SecondQuantization
