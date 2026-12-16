import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Operators

set_option linter.style.header false

/-!
# Completed free-fermion Gibbs state and ladder intertwining

The common pure-point grand-canonical Gibbs density acts on fermionic occupations.
The creation relation follows from the occupation energy shift and annihilation by
adjunction. Compare Dereziński, §5.7, Theorem 18(1,3), with `pᵢ = exp(-β (εᵢ - μ))`.
Only scalar inversion at a fixed mode is needed, not a bounded inverse of `p` or `ρ`.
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
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op * completedCreate i =
      Complex.exp (-(β : ℂ) * ((ε i - μ : ℝ) : ℂ)) •
        (completedCreate i *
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
  · refine Or.inr ⟨insertOccupation i n, (fermionSign i n : ℂ),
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
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op * completedAnnihilate i =
      Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) •
        (completedAnnihilate i *
          (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op) := by
  have h := congrArg star (grandCanonicalGibbsDensityOperator_comp_create ε β μ hsum i)
  rw [star_mul, star_smul, star_mul, star_completedCreate,
    (Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).isSelfAdjoint.star_eq,
    neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.star_def, Complex.conj_ofReal] at h
  rw [h, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

end
end SecondQuantization.Fermionic
