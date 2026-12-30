import LeanCondensedMatter.Math.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal

set_option linter.style.header false

/-!
# Canonical Gibbs density on the full completed Fock space

A fixed-number canonical density can be represented on the full Fock space by
extending its positive Boltzmann weights by zero outside the chosen sector.
This keeps the full algebra of creation and annihilation operators available.

The construction reuses the common diagonal density operator. Its partition sum
equals the sharp-number sector partition function, and its diagonal probabilities
agree with the sector Gibbs state. No Wick or unrestricted KMS property is assumed.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory

noncomputable section

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- Unnormalized canonical Boltzmann weights on the full occupation Fock basis:
zero outside the sector with total particle number `N`. -/
noncomputable def canonicalFullGibbsWeight (ε : Mode → ℝ) (β : ℝ) (N : ℕ) :
    Config → ℝ :=
  Function.extend
    (Subtype.val : ParticleNumberSector Mode Config N → Config)
    (fun n : ParticleNumberSector Mode Config N =>
      eigenbasisBoltzmannWeight
        (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n) 0

/-- Extending the restricted weights by zero preserves their partition sum. -/
theorem canonicalFullGibbsWeight_hasSum (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    HasSum (canonicalFullGibbsWeight (Config := Config) ε β N)
      (canonicalPartitionFunction (Config := Config) ε β N) :=
  (hasSum_extend_zero Subtype.val_injective).2
    (eigenbasisBoltzmannWeight_summable _ _ hsum).hasSum

/-- On the chosen sector the extended weight equals the original Boltzmann weight. -/
@[simp]
theorem canonicalFullGibbsWeight_apply_sector (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    (n : ParticleNumberSector Mode Config N) :
    canonicalFullGibbsWeight (Config := Config) ε β N n.val =
      eigenbasisBoltzmannWeight
        (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n := by
  simp only [canonicalFullGibbsWeight, Subtype.val_injective.extend_apply]

/-- Outside the prescribed sector the canonical weight vanishes. -/
theorem canonicalFullGibbsWeight_apply_of_ne (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    (c : Config) (hc : particleNumber (Mode := Mode) c ≠ N) :
    canonicalFullGibbsWeight (Config := Config) ε β N c = 0 := by
  unfold canonicalFullGibbsWeight
  apply Function.extend_apply'
  rintro ⟨n, rfl⟩
  exact hc n.property

/-- The canonical Gibbs density on the entire completed Fock space, supported
exactly on occupation configurations with particle number `N`. -/
noncomputable def canonicalFullGibbsDensityOperator
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    DensityOperator (CompletedFock Config) :=
  let hw := canonicalFullGibbsWeight_hasSum ε β N hsum
  diagonalDensityOperator completedHilbertBasis (canonicalFullGibbsWeight ε β N)
    (Function.extend_nonneg (fun n => eigenbasisBoltzmannWeight_nonneg _ _ n) le_rfl)
    hw.summable (by rw [hw.tsum_eq]; exact canonicalPartitionFunction_pos ε β N hsum)

/-- The full-Fock canonical Gibbs operator acts diagonally with the
normalized zero-extended Boltzmann weight. -/
theorem canonicalFullGibbsDensityOperator_apply_basis
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (c : Config) :
    (canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).op
        (completedBasisState c) =
      (((canonicalPartitionFunction (Config := Config) ε β N)⁻¹ *
        canonicalFullGibbsWeight ε β N c : ℝ) : ℂ) • completedBasisState c := by
  have hw := canonicalFullGibbsWeight_hasSum ε β N hsum
  have _hZ := (canonicalPartitionFunction_pos ε β N hsum).ne'
  rw [← hw.tsum_eq, canonicalFullGibbsDensityOperator]
  exact diagonalDensityOperator_apply_basis _ _ _ _ _ c

/-- The full-Fock canonical state has the same diagonal occupation probabilities
as the fixed-number sector state on every admitted configuration. -/
theorem canonicalFullGibbsDensityOperator_apply_basis_of_sector
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (n : ParticleNumberSector Mode Config N) :
    (canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).op
        (completedBasisState n.val) =
      (eigenbasisGibbsProbability
        (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n : ℂ) •
        completedBasisState n.val := by
  rw [canonicalFullGibbsDensityOperator_apply_basis ε β N hsum n.val,
    canonicalFullGibbsWeight_apply_sector, eigenbasisGibbsProbability_eq _ _ hsum]
  rfl

/-- The canonical density annihilates basis states in all other particle-number sectors. -/
theorem canonicalFullGibbsDensityOperator_apply_basis_of_ne
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (c : Config) (hc : particleNumber (Mode := Mode) c ≠ N) :
    (canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).op
        (completedBasisState c) = 0 := by
  rw [canonicalFullGibbsDensityOperator_apply_basis ε β N hsum c]
  simp [canonicalFullGibbsWeight_apply_of_ne ε β N c hc]

/-- The full-Fock canonical expectation is the sum of the diagonal series
on the fixed-number sector, even if the bounded operator mixes sectors. -/
theorem hasSum_canonicalFullGibbsDensityOperator_expectation_sector
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (A : CompletedFock Config →L[ℂ] CompletedFock Config) :
    HasSum (fun n : ParticleNumberSector Mode Config N =>
      (eigenbasisGibbsProbability
        (fun m : ParticleNumberSector Mode Config N => occupationEnergy ε m.val) β n : ℂ) *
        inner ℂ (completedBasisState n.val) (A (completedBasisState n.val)))
      ((canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).expectation A) := by
  let ρ := canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum
  have _hZ := (canonicalPartitionFunction_pos ε β N hsum).ne'
  let w : Config → ℝ := fun c =>
    (canonicalPartitionFunction (Config := Config) ε β N)⁻¹ * canonicalFullGibbsWeight ε β N c
  let g : Config → ℂ := fun c =>
    (w c : ℂ) * inner ℂ (completedBasisState c) (A (completedBasisState c))
  have hfull : HasSum g (ρ.expectation A) :=
    ρ.hasSum_expectation_diagonal A completedHilbertBasis w
      (canonicalFullGibbsDensityOperator_apply_basis ε β N hsum)
  have hs : Function.support g ⊆ {c : Config | particleNumber (Mode := Mode) c = N} := by
    refine Function.support_subset_iff'.2 fun c hc => ?_
    simp [g, w, canonicalFullGibbsWeight_apply_of_ne ε β N c hc]
  refine ((hasSum_subtype_iff_of_support_subset hs).2 hfull).congr_fun fun n => ?_
  simp only [Function.comp_apply, g, w, canonicalFullGibbsWeight_apply_sector,
    eigenbasisGibbsProbability_eq _ _ hsum, canonicalPartitionFunction]

end

end Common
end SecondQuantization
