import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Completed free-fermion Gibbs state and ladder intertwining

The common pure-point grand-canonical Gibbs density acts on fermionic occupations.
This module proves its bounded creation/annihilation intertwining identities directly
from the common occupation-basis action and the fermionic occupation-shift formulas.
The Gibbs generator is `K = H - μ N̂` while physical time evolution remains under `H`.
-/

namespace SecondQuantization.Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

/-- Completed free-Gibbs creation intertwining:
`ρβ,μ aᵢ† = exp (-β (εᵢ - μ)) aᵢ† ρβ,μ` as an identity of bounded operators. -/
theorem grandCanonicalGibbsDensityOperator_comp_create
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) (i : Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op.comp (completedCreate i) =
      Complex.exp (-(β : ℂ) * ((ε i - μ : ℝ) : ℂ)) •
        ((completedCreate i).comp
          (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op) := by
  rw [show -(β : ℂ) * ((ε i - μ : ℝ) : ℂ) =
      ((-(ε i - μ) * β : ℝ) : ℂ) by push_cast; ring]
  apply eigenbasisGibbsDensityOperator_comp_eq_smul_comp_of_basis_shift
    (Common.completedHilbertBasis (Config := Occupation Mode))
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β (-(ε i - μ)) hsum
  intro n
  simp only [Common.completedHilbertBasis_apply]
  by_cases hi : i ∈ n
  · exact Or.inl (completedCreate_basisState_of_mem hi)
  · refine Or.inr ⟨insertOccupation i n, fermionPhase i n,
      completedCreate_basisState_of_not_mem hi, ?_⟩
    simp only [Common.grandCanonicalEnergy_eq_shifted]
    change fermionEnergy (fun k => ε k - μ) n -
      fermionEnergy (fun k => ε k - μ) (insertOccupation i n) = _
    rw [fermionEnergy_insertOccupation_of_not_mem hi]
    ring

/-- Completed free-Gibbs annihilation intertwining:
`ρβ,μ aᵢ = exp (β (εᵢ - μ)) aᵢ ρβ,μ` as an identity of bounded operators. -/
theorem grandCanonicalGibbsDensityOperator_comp_annihilate
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) (i : Mode) :
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op.comp (completedAnnihilate i) =
      Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) •
        ((completedAnnihilate i).comp
          (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op) := by
  rw [show (β : ℂ) * ((ε i - μ : ℝ) : ℂ) =
      (((ε i - μ) * β : ℝ) : ℂ) by push_cast; ring]
  apply eigenbasisGibbsDensityOperator_comp_eq_smul_comp_of_basis_shift
    (Common.completedHilbertBasis (Config := Occupation Mode))
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β (ε i - μ) hsum
  intro n
  simp only [Common.completedHilbertBasis_apply]
  by_cases hi : i ∈ n
  · refine Or.inr ⟨removeOccupation i n, fermionPhase i n,
      completedAnnihilate_basisState_of_mem hi, ?_⟩
    simp only [Common.grandCanonicalEnergy_eq_shifted]
    change fermionEnergy (fun k => ε k - μ) n -
      fermionEnergy (fun k => ε k - μ) (removeOccupation i n) = _
    rw [fermionEnergy_removeOccupation_of_mem hi]
    ring
  · exact Or.inl (completedAnnihilate_basisState_of_not_mem hi)

end
end SecondQuantization.Fermionic
