import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateIsometry
import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalFullFock
import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalSector

set_option linter.style.header false

/-!
# Compatibility of canonical Gibbs states on a sector and on full Fock space

The full-Fock canonical density is the isometric zero extension of its fixed-number
sector representative, not an independent thermal state. In particular, this
identification does not assume that individual field operators preserve particle number.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory

noncomputable section

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- The canonical density on the full completed Fock space is the zero extension
of the Gibbs density on its fixed-number sector, as a bounded operator.
The inclusion is an isometry and pullback is its Hilbert adjoint. -/
theorem canonicalFullGibbsDensityOperator_eq_sector_embedding
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    (canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).op =
      (completedCoordinateEmbedding
        (Subtype.val : ParticleNumberSector Mode Config N → Config)
        Subtype.val_injective).toContinuousLinearMap.comp
        ((canonicalGibbsDensityOperator (Config := Config) ε β N hsum).op.comp
          (completedCoordinatePullback
            (Subtype.val : ParticleNumberSector Mode Config N → Config)
            Subtype.val_injective)) := by
  classical
  let e := completedCoordinateEmbedding
    (Subtype.val : ParticleNumberSector Mode Config N → Config) Subtype.val_injective
  let p := completedCoordinatePullback
    (Subtype.val : ParticleNumberSector Mode Config N → Config) Subtype.val_injective
  let ρ := canonicalGibbsDensityOperator (Config := Config) ε β N hsum
  let σ := canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum
  change σ.op = e.toContinuousLinearMap.comp (ρ.op.comp p)
  apply continuousLinearMap_ext_completedBasis
  intro c
  change σ.op (completedBasisState c) = e (ρ.op (p (completedBasisState c)))
  by_cases hc : particleNumber (Mode := Mode) c = N
  · let n : ParticleNumberSector Mode Config N := ⟨c, hc⟩
    change σ.op (completedBasisState n.val) = e (ρ.op (p (completedBasisState n.val)))
    simp only [σ, ρ, p, e, canonicalFullGibbsDensityOperator_apply_basis_of_sector,
      completedCoordinatePullback_basisState_of_image,
      canonicalGibbsDensityOperator_apply_basis, map_smul,
      completedCoordinateEmbedding_basisState]
  · have hnot : c ∉ Set.range
        (Subtype.val : ParticleNumberSector Mode Config N → Config) := by
      rintro ⟨n, rfl⟩
      exact hc n.property
    rw [show σ.op (completedBasisState c) = 0 from
      canonicalFullGibbsDensityOperator_apply_basis_of_ne ε β N hsum c hc,
      show p (completedBasisState c) = 0 from
        completedCoordinatePullback_basisState_of_not_mem
          (Subtype.val : ParticleNumberSector Mode Config N → Config)
          Subtype.val_injective c hnot]
    simp

/-- The fixed-number canonical state on the full completed Fock space is
invariant under a common one-particle energy offset. The proof transports
the sector result through the actual zero-extension representation. -/
theorem canonicalFullGibbsDensityOperator_shift_invariant
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (C : ℝ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β) :
    canonicalFullGibbsDensityOperator (Config := Config)
        (fun i => ε i + C) β N
        (canonicalGibbsSummable_shift ε β N C hsum) =
      canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum := by
  apply DensityOperator.ext
  rw [canonicalFullGibbsDensityOperator_eq_sector_embedding,
    canonicalFullGibbsDensityOperator_eq_sector_embedding,
    canonicalGibbsDensityOperator_shift_invariant]

/-- A bounded full-Fock observable has the same canonical expectation as its
compression to the fixed-number sector. The observable need not preserve
particle number; the density is zero outside its sector. -/
theorem canonicalFullGibbsDensityOperator_expectation_eq_sector
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (fun n : ParticleNumberSector Mode Config N => occupationEnergy ε n.val) β)
    (A : CompletedFock Config →L[ℂ] CompletedFock Config) :
    (canonicalFullGibbsDensityOperator (Config := Config) ε β N hsum).expectation A =
      (canonicalGibbsDensityOperator (Config := Config) ε β N hsum).expectation
        ((completedCoordinatePullback
          (Subtype.val : ParticleNumberSector Mode Config N → Config)
          Subtype.val_injective).comp
          (A.comp
            (completedCoordinateEmbedding
              (Subtype.val : ParticleNumberSector Mode Config N → Config)
              Subtype.val_injective).toContinuousLinearMap)) := by
  classical
  let ρ := canonicalGibbsDensityOperator (Config := Config) ε β N hsum
  let B := (completedCoordinatePullback
    (Subtype.val : ParticleNumberSector Mode Config N → Config)
    Subtype.val_injective).comp
    (A.comp
      (completedCoordinateEmbedding
        (Subtype.val : ParticleNumberSector Mode Config N → Config)
        Subtype.val_injective).toContinuousLinearMap)
  let E : ParticleNumberSector Mode Config N → ℝ := fun n => occupationEnergy ε n.val
  apply (hasSum_canonicalFullGibbsDensityOperator_expectation_sector ε β N hsum A).unique
  refine (ρ.hasSum_expectation_diagonal B completedHilbertBasis
    (eigenbasisGibbsProbability E β)
    (canonicalGibbsDensityOperator_apply_basis ε β N hsum)).congr_fun fun n => ?_
  exact congrArg (fun z : ℂ => (eigenbasisGibbsProbability E β n : ℂ) * z)
    (inner_completedBasisState_coordinatePullback_comp
      (Subtype.val : ParticleNumberSector Mode Config N → Config)
      Subtype.val_injective A n).symm

end

end Common
end SecondQuantization
