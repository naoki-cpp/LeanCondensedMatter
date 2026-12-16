import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.BoltzmannSummability
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonicalSectorDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.Diagonal

set_option linter.style.header false

/-!
# Completed free-fermion grand-canonical total-number expectation

The completed total-number operator can be unbounded on infinite mode spaces, so it is not passed to
`DensityOperator.expectation`, whose observable argument is bounded. Instead its Gibbs expectation
is the spectral series of its occupation-basis eigenvalues. For the free fermion gas, the
one-particle trace condition already gives absolute convergence: doubling every mode weight
preserves summability and multiplies each configuration weight by `2^N`. Compare Dereziński,
arXiv:math-ph/0511030, §11, (95)–(96) and §11.1, the fermionic partition determinant.

The operator and its maximal domain remain owned by `Fermionic.CompletedSpace.Diagonal`. This module
relates their completed Gibbs matrix elements to the common particle-number spectral expectation,
using the common grand-canonical integrability condition. Generic pure-point energy expectations
remain in `QuantumTheory.Gibbs.Boltzmann`.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

/-- The free fermionic Gibbs weight has finite first number moment whenever it is
normalizable. This uses the finite-subset product, not a general trace-class implication. -/
theorem grandCanonicalParticleNumberIntegrable_of_gibbsSummable
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    Common.GrandCanonicalParticleNumberIntegrable (Config := Occupation Mode) ε β μ := by
  let ξ := fun i => ε i - μ
  have hmode : EigenbasisGibbsSummable ξ β :=
    (grandCanonicalGibbsSummable_iff_mode ε β μ).mp hsum
  have hdouble := ((eigenbasisBoltzmannWeight_summable ξ β hmode).mul_left (2 : ℝ)).norm
  have hprod := summable_finsetProd_of_summable_norm hdouble
  have hN : Summable fun n : Occupation Mode =>
      eigenbasisBoltzmannWeight (fermionEnergy ξ) β n * (n.card : ℝ) := by
    refine hprod.of_norm_bounded fun n => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (eigenbasisBoltzmannWeight_nonneg _ _ _)
      (Nat.cast_nonneg _)), eigenbasisBoltzmannWeight_fermionEnergy_eq_prod,
      Finset.prod_mul_distrib, Finset.prod_const]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.card.lt_two_pow_self.le)
      (Finset.prod_nonneg fun _ _ => eigenbasisBoltzmannWeight_nonneg _ _ _)
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ = fermionEnergy ξ :=
    funext (Common.grandCanonicalEnergy_eq_shifted ε μ)
  unfold Common.GrandCanonicalParticleNumberIntegrable
  simp only [eigenbasisGibbsProbability, hE, mul_assoc]
  refine ((hN.mul_left (eigenbasisPartitionFunction (fermionEnergy ξ) β)⁻¹).norm).congr ?_
  intro n
  rw [← particleNumber_eq_card n]

/-- The diagonal matrix elements of the actual completed Gibbs density operator composed with the
completed total-number operator sum to the real spectral expectation. -/
theorem hasSum_grandCanonicalGibbsDensityOperator_totalNumber_diagonal
    (ε : Mode → ℝ) (β μ : ℝ) (hsum : EigenbasisGibbsSummable
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) :
    HasSum
      (fun n : Occupation Mode =>
        inner ℂ (completedBasisState n)
          ((Common.grandCanonicalGibbsDensityOperator (Config := Occupation Mode) ε β μ hsum).op
            (completedTotalNumberOperator
              ⟨completedBasisState n, completedBasisState_mem_completedTotalNumberDomain n⟩)))
      (Common.grandCanonicalParticleNumberExpectation (Config := Occupation Mode) ε β μ : ℂ) := by
  have hcast :=
    (Common.hasSum_grandCanonicalParticleNumberExpectation
      (Config := Occupation Mode) ε β μ
      (grandCanonicalParticleNumberIntegrable_of_gibbsSummable ε β μ hsum)).mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hcast
  exact HasSum.congr_fun hcast fun n => by
    symm
    have hnorm : ‖completedBasisState n‖ = 1 := by
      rw [← completedOccupationHilbertBasis_apply]
      exact (completedOccupationHilbertBasis (Mode := Mode)).orthonormal.norm_eq_one n
    rw [completedTotalNumberOperator_basisState, map_smul]
    simp only [completedBasisState] at hnorm ⊢
    rw [Common.grandCanonicalGibbsDensityOperator_apply_basis,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
    ring

end
end Fermionic
end SecondQuantization
