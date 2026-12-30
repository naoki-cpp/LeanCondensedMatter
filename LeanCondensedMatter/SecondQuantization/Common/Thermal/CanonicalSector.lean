import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis

set_option linter.style.header false

/-!
# Fixed-particle-number canonical Gibbs states

The canonical ensemble at sharp particle number `N` is built on the Hilbert space
`ℓ²(ParticleNumberSector Mode Config N, ℂ)`. This construction depends only on the
statistics-independent occupation number and noninteracting configuration energy.

Normalization reuses `QuantumTheory.eigenbasisGibbsDensityOperator`. A sector need
not be nonempty, and even a nonempty sector can have infinitely many configurations:
both nonemptiness and Boltzmann summability are explicit prerequisites.

This is a sector state, not its zero extension to the full occupation Fock space.
No Gaussian/Wick or full-field KMS property is asserted.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory

noncomputable section

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- The canonical Gibbs state on the completed fixed-number sector. -/
noncomputable def canonicalGibbsDensityOperator
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    DensityOperator (CompletedFock (ParticleNumberSector Mode Config N)) :=
  eigenbasisGibbsDensityOperator
    (completedHilbertBasis (Config := ParticleNumberSector Mode Config N))
    (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β hsum

/-- The canonical density acts by normalized Boltzmann probabilities in its own sector. -/
@[simp]
theorem canonicalGibbsDensityOperator_apply_basis
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (n : ParticleNumberSector Mode Config N) :
    (canonicalGibbsDensityOperator (Config := Config) ε β N hsum).op
        (completedBasisState n) =
      (eigenbasisGibbsProbability
        (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n : ℂ) •
        completedBasisState n := by
  exact eigenbasisGibbsDensityOperator_apply_basis completedHilbertBasis
    (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β hsum n

/-- A uniform one-particle energy shift is constant on a fixed-number sector. -/
private theorem canonicalSectorEnergy_shift_eq (ε : Mode → ℝ) (N : ℕ) (C : ℝ) :
    (fun n : ParticleNumberSector Mode Config N =>
      occupationEnergy (fun i => ε i + C) n.val) =
    (fun n : ParticleNumberSector Mode Config N =>
      occupationEnergy ε n.val + C * (N : ℝ)) := by
  funext n
  rw [occupationEnergy_add_const, n.property]

/-- An energy-reference shift does not change convergence of the canonical
sector Boltzmann weights. -/
theorem canonicalGibbsSummable_shift (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (C : ℝ)
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N =>
        occupationEnergy (fun i => ε i + C) n.val) β := by
  rw [canonicalSectorEnergy_shift_eq]
  exact eigenbasisGibbsSummable_add_const
    (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val)
    β (C * (N : ℝ)) hsum

/-- Shifting all single-particle energies by the same constant leaves the
normalized canonical Gibbs state on a fixed-number sector unchanged. -/
theorem canonicalGibbsDensityOperator_shift_invariant
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (C : ℝ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    canonicalGibbsDensityOperator (Config := Config) (fun i => ε i + C) β N
        (canonicalGibbsSummable_shift ε β N C hsum) =
      canonicalGibbsDensityOperator (Config := Config) ε β N hsum := by
  classical
  apply DensityOperator.ext
  refine completedHilbertBasis.ext_continuousLinearMap fun n => ?_
  simp only [completedHilbertBasis_apply]
  rw [canonicalGibbsDensityOperator_apply_basis,
    canonicalGibbsDensityOperator_apply_basis]
  simp only [canonicalSectorEnergy_shift_eq, eigenbasisGibbsProbability_add_const _ _ _ hsum]

end

end Common
end SecondQuantization
