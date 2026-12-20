import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Diagonal
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Product domains for completed fermionic operators

The bounded ladder operators preserve the free Hamiltonian's maximal weighted domain.
The weighted composition theorem in Common supplies both domain invariance
and the commutator on that domain; only the fermionic occupation-energy shifts are specialized here.
-/

namespace SecondQuantization
namespace Fermionic

noncomputable section

variable {Mode : Type*}

private theorem coe_fermionEnergy_eq_toggleOccupation_add [DecidableEq Mode]
    (ε : Mode → ℝ) (i : Mode) (n : Occupation Mode) (q : ℂ)
    (hq : (if i ∈ n then (ε i : ℂ) else -(ε i : ℂ)) = q) :
    (fermionEnergy ε n : ℂ) = (fermionEnergy ε (toggleOccupation i n) : ℂ) + q := by
  rw [← hq]
  simpa only [Complex.ofReal_add, apply_ite, Complex.ofReal_neg] using
    congrArg Complex.ofReal (fermionEnergy_eq_toggleOccupation_add ε i n)

variable [LinearOrder Mode]

/-- Bounded fermionic creation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedCreate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ (completedFreeHamiltonian ε).domain) :
    completedCreate i ψ ∈ (completedFreeHamiltonian ε).domain :=
  Common.mem_completedDiagonalDomain_of_weightedComposition
    (fun n => (fermionEnergy ε n : ℂ)) (ε i : ℂ) (completedCreate i)
    (completedCreate_apply i) (fun n h => coe_fermionEnergy_eq_toggleOccupation_add ε i n _ (by simp [h])) hψ

/-- Bounded fermionic annihilation preserves the maximal domain of the completed free Hamiltonian. -/
theorem completedAnnihilate_mem_completedFreeHamiltonianDomain
    (ε : Mode → ℝ) (i : Mode) {ψ : CompletedFockSpace Mode}
    (hψ : ψ ∈ (completedFreeHamiltonian ε).domain) :
    completedAnnihilate i ψ ∈ (completedFreeHamiltonian ε).domain :=
  Common.mem_completedDiagonalDomain_of_weightedComposition
    (fun n => (fermionEnergy ε n : ℂ)) (-(ε i : ℂ)) (completedAnnihilate i)
    (completedAnnihilate_apply i) (fun n h => coe_fermionEnergy_eq_toggleOccupation_add ε i n _ (by simp [h])) hψ

/-- The completed free-Hamiltonian creation commutator on its invariant domain. -/
theorem completedFreeHamiltonian_create_commutator (ε : Mode → ℝ) (i : Mode) :
    (completedFreeHamiltonian ε).toFun.comp
        ((completedCreate i).toLinearMap.restrict
          (p := (completedFreeHamiltonian ε).domain) (q := (completedFreeHamiltonian ε).domain)
          (fun _ hψ => completedCreate_mem_completedFreeHamiltonianDomain ε i hψ)) -
      (completedCreate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun =
      (ε i : ℂ) • ((completedCreate i).toLinearMap.comp ((completedFreeHamiltonian ε).domain).subtype) :=
  Common.completedDiagonalOperator_commutator_of_weightedComposition
    (fun n => (fermionEnergy ε n : ℂ)) (ε i : ℂ) (completedCreate i)
    (completedCreate_apply i) (fun n h => coe_fermionEnergy_eq_toggleOccupation_add ε i n _ (by simp [h]))

/-- The completed free-Hamiltonian annihilation commutator on its invariant domain. -/
theorem completedFreeHamiltonian_annihilate_commutator (ε : Mode → ℝ) (i : Mode) :
    (completedFreeHamiltonian ε).toFun.comp
        ((completedAnnihilate i).toLinearMap.restrict
          (p := (completedFreeHamiltonian ε).domain) (q := (completedFreeHamiltonian ε).domain)
          (fun _ hψ => completedAnnihilate_mem_completedFreeHamiltonianDomain ε i hψ)) -
      (completedAnnihilate i).toLinearMap.comp (completedFreeHamiltonian ε).toFun =
      (-(ε i : ℂ)) •
        ((completedAnnihilate i).toLinearMap.comp ((completedFreeHamiltonian ε).domain).subtype) :=
  Common.completedDiagonalOperator_commutator_of_weightedComposition
    (fun n => (fermionEnergy ε n : ℂ)) (-(ε i : ℂ)) (completedAnnihilate i)
    (completedAnnihilate_apply i) (fun n h => coe_fermionEnergy_eq_toggleOccupation_add ε i n _ (by simp [h]))

end
end Fermionic
end SecondQuantization
