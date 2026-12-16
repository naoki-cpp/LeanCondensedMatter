import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis

set_option linter.style.header false

/-!
# Grand-canonical Gibbs states in the occupation basis

The full-Fock density requires summable weights even for finitely many bosonic modes.
Models determine whether the counted charge is conserved; the thermal generator
`H - μ N` does not replace the Hamiltonian in physical time evolution.
-/

namespace SecondQuantization.Common

open QuantumTheory

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- Normalized full-Fock grand-canonical Gibbs density at explicit chemical
potential `μ`. No additional finite-mode hypothesis is imposed. -/
noncomputable def grandCanonicalGibbsDensityOperator
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β) :
    DensityOperator (CompletedFock Config) := by
  letI : Nonempty Config :=
    ⟨OccupationBasis.vacuum (Mode := Mode) (Config := Config)⟩
  exact eigenbasisGibbsDensityOperator
    (completedHilbertBasis (Config := Config))
    (grandCanonicalEnergy (Config := Config) ε μ) β hsum

/-- Grand-canonical Gibbs probabilities on occupation-basis vectors. -/
@[simp]
theorem grandCanonicalGibbsDensityOperator_apply_basis
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable (grandCanonicalEnergy (Config := Config) ε μ) β)
    (n : Config) :
    (grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum).op
      (completedBasisState n) =
      (eigenbasisGibbsProbability
        (grandCanonicalEnergy (Config := Config) ε μ) β n : ℂ) •
        completedBasisState n := by
  let : Nonempty Config :=
    ⟨OccupationBasis.vacuum (Mode := Mode) (Config := Config)⟩
  exact eigenbasisGibbsDensityOperator_apply_basis completedHilbertBasis
    (grandCanonicalEnergy (Config := Config) ε μ) β hsum n

/-- Shifting the one-particle energies and the chemical potential by the same constant
preserves the normalized density operator on the full occupation Fock space whenever the
grand-canonical weights are summable. -/
theorem grandCanonicalGibbsDensityOperator_shift_invariant
    (ε : Mode → ℝ) (β μ C : ℝ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    grandCanonicalGibbsDensityOperator (Config := Config)
        (fun i => ε i + C) β (μ + C)
        ((grandCanonicalGibbsSummable_shift_iff (Config := Config) ε β μ C).2 hsum) =
      grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum := by
  unfold grandCanonicalGibbsDensityOperator
  simp only [grandCanonicalEnergy_shift_eq]

end SecondQuantization.Common
