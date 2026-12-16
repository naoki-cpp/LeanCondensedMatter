import LeanCondensedMatter.Math.OperatorTheory.Diagonal
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateProjection
import LeanCondensedMatter.SecondQuantization.Common.Thermal.CanonicalFullFock
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonicalSectorDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical

set_option linter.style.header false

/-!
# Density-operator compatibility of canonical and grand-canonical Gibbs states

The scalar sector weights, summability, probabilities, and partition-function
decomposition are owned by GrandCanonicalSectorDecomposition. This module
uses those scalar identities to identify the sharp-number compression of the
full-Fock grand-canonical Gibbs density with the zero-extended canonical density
scaled by the sector probability.

The equality holds on the completed occupation Fock space without a finite-mode
assumption or CCR/CAR. The compressed operator need not have trace one.
-/

namespace SecondQuantization
namespace Common

open QuantumTheory
open ContinuousLinearMap

noncomputable section

variable {Mode Config : Type*} [OccupationBasis Mode Config]

/-- A particle-number compression of the grand-canonical density equals the
full-Fock zero extension of the canonical density scaled by the probability
of that sector. This is an equality of bounded operators; the compressed
operator is generally unnormalized and is not itself a density state. -/
theorem grandCanonicalGibbsDensityOperator_compress_sector
    (ε : Mode → ℝ) (β μ : ℝ) (N : ℕ)
    [Nonempty (ParticleNumberSector Mode Config N)]
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    completedCoordinateProjection (fun c : Config => particleNumber (Mode := Mode) c = N) *
      ((grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum).op *
        completedCoordinateProjection (fun c : Config => particleNumber (Mode := Mode) c = N)) =
      (grandCanonicalSectorProbability (Config := Config) ε β μ N : ℂ) •
        (canonicalFullGibbsDensityOperator (Config := Config) ε β N
          (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).op := by
  classical
  apply continuousLinearMap_ext_completedBasis
  intro c
  by_cases hc : particleNumber (Mode := Mode) c = N
  · let n : ParticleNumberSector Mode Config N := ⟨c, hc⟩
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      completedCoordinateProjection_basisState, hc, ↓reduceIte,
      grandCanonicalGibbsDensityOperator_apply_basis, map_smul, smul_apply]
    rw [grandCanonicalGibbsProbability_of_sector ε β μ N hsum n,
      canonicalFullGibbsDensityOperator_apply_basis_of_sector ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) n,
      smul_smul, Complex.ofReal_mul]
  · simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      completedCoordinateProjection_basisState,
      hc, ↓reduceIte, map_zero, smul_apply,
      canonicalFullGibbsDensityOperator_apply_basis_of_ne ε β N
        (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) c hc, smul_zero]

open Classical in
/-- Regroup a convergent occupation sum using the sums on nonempty sectors.
An empty sector contributes zero without requiring a canonical state. -/
private theorem hasSum_particleNumberSectors {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : Config → E} {s : E} (h : HasSum f s)
    {g : (N : ℕ) → Nonempty (ParticleNumberSector Mode Config N) → E}
    (hg : ∀ N hN, HasSum (fun n : ParticleNumberSector Mode Config N => f n.val) (g N hN)) :
    HasSum (fun N => if hN : Nonempty (ParticleNumberSector Mode Config N) then g N hN else 0) s := by
  refine (h.tsum_fiberwise (particleNumber (Mode := Mode))).congr_fun fun N => ?_
  by_cases hN : Nonempty (ParticleNumberSector Mode Config N)
  · simp only [dite_eq_left hN]
    exact (hg N hN).tsum_eq.symm
  · letI : IsEmpty (ParticleNumberSector Mode Config N) := ⟨fun n => hN ⟨n⟩⟩
    simp only [dite_eq_right hN]
    change 0 = ∑' n : ParticleNumberSector Mode Config N, f n.val
    simp

open Classical in
/-- The grand-canonical density is the operator-norm convergent sum of its
sharp-number blocks. Every nonempty block is the sector probability times the
zero-extended canonical density, while empty sectors contribute zero.
The total operator is trace class; the asserted convergence is in operator norm. -/
theorem hasSum_grandCanonicalGibbsDensityOperator_op_canonical
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β) :
    HasSum (fun N : ℕ =>
      if hN : Nonempty (ParticleNumberSector Mode Config N) then
        letI : Nonempty (ParticleNumberSector Mode Config N) := hN
        (grandCanonicalSectorProbability (Config := Config) ε β μ N : ℂ) •
          (canonicalFullGibbsDensityOperator (Config := Config) ε β N
            (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).op
      else 0)
      ((grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum).op) := by
  classical
  let ρ := grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum
  let b := completedHilbertBasis (Config := Config)
  let a : Config → ℂ := fun c =>
    (eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c : ℂ)
  letI : Nonempty Config := ⟨OccupationBasis.vacuum Mode⟩
  have ha : Summable (fun c => ‖a c‖) :=
    (Complex.hasSum_ofReal.mpr (hasSum_eigenbasisGibbsProbability _ _ hsum)).summable.norm
  have hfull : HasSum (b.diagonalTerm a) ρ.op :=
    (HilbertBasis.summable_diagonalTerm b a ha).hasSum
  refine hasSum_particleNumberSectors (Mode := Mode) hfull ?_
  intro N hN
  let P := fun c : Config => particleNumber (Mode := Mode) c = N
  rw [← grandCanonicalGibbsDensityOperator_compress_sector ε β μ N hsum]
  exact b.hasSum_diagonalTerm_compression hfull P (completedCoordinateProjection P)
    (fun c => by simp [b])

open Classical in
/-- Every bounded grand-canonical expectation is a probability-weighted mixture
of full-Fock canonical expectations. Trace-class summability of the diagonal
expectation series justifies regrouping by particle number; operator-norm
convergence of the density-sector series alone would not justify this exchange.
No particle-number conservation assumption on the bounded observable is needed. -/
theorem hasSum_grandCanonicalGibbsDensityOperator_expectation_canonical
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : EigenbasisGibbsSummable
      (grandCanonicalEnergy (Config := Config) ε μ) β)
    (A : CompletedFock Config →L[ℂ] CompletedFock Config) :
    HasSum (fun N : ℕ =>
      if hN : Nonempty (ParticleNumberSector Mode Config N) then
        letI : Nonempty (ParticleNumberSector Mode Config N) := hN
        (grandCanonicalSectorProbability (Config := Config) ε β μ N : ℂ) *
          (canonicalFullGibbsDensityOperator (Config := Config) ε β N
            (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum)).expectation A
      else 0)
      ((grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum).expectation A) := by
  classical
  let ρ := grandCanonicalGibbsDensityOperator (Config := Config) ε β μ hsum
  let f : Config → ℂ := fun c =>
    (eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β c : ℂ) *
      inner ℂ (completedBasisState c) (A (completedBasisState c))
  have hfull : HasSum f (ρ.expectation A) :=
    ρ.hasSum_expectation_diagonal A completedHilbertBasis
      (eigenbasisGibbsProbability (grandCanonicalEnergy ε μ) β)
      (grandCanonicalGibbsDensityOperator_apply_basis ε β μ hsum)
  refine hasSum_particleNumberSectors (Mode := Mode) hfull ?_
  intro N hN
  have hsector := hasSum_canonicalFullGibbsDensityOperator_expectation_sector ε β N
    (canonicalGibbsSummable_of_grandCanonical ε β μ N hsum) A
  refine (hsector.mul_left
    (grandCanonicalSectorProbability (Config := Config) ε β μ N : ℂ)).congr_fun ?_
  intro n
  simp only [f, grandCanonicalGibbsProbability_of_sector ε β μ N hsum n,
    Complex.ofReal_mul, mul_assoc]

end

end Common
end SecondQuantization
