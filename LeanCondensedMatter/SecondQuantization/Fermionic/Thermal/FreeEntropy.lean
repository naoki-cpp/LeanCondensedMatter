import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.BoltzmannSummability
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisEntropy

set_option linter.style.header false

/-!
# Entropy of the finite free-fermion Gibbs state

The public entropy endpoint uses the generic finite pure-point Gibbs density state
at the explicit grand-canonical energy `K(n) = E(n) - μ N(n)`, not a fixed-`N`
canonical state or a new fermion-specific density constructor.
The generic identity `S = β ⟨K⟩ + log Ξ`, together with the finite fermionic
product factorization, reduces entropy to independent binary mode entropies.
The mode probabilities are the diagonal number-projector means. Each occupied
mode contributes once to the energy, without any one-body coordinate transport.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

private theorem binaryEntropy_fermiDiracOccupation
    (ε : Mode → ℝ) (β : ℝ) (i : Mode) :
    Real.negMulLog (Common.thermalOccupation .fermion ε β i) +
        Real.negMulLog (1 - Common.thermalOccupation .fermion ε β i) =
      (β * ε i) * Common.thermalOccupation .fermion ε β i +
        Real.log (1 + Real.exp (-β * ε i)) := by
  have hden : 1 + Real.exp (-β * ε i) ≠ 0 := by positivity
  have hf : Common.thermalOccupation .fermion ε β i =
      Real.exp (-β * ε i) / (1 + Real.exp (-β * ε i)) := by
    simp only [Common.thermalOccupation, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one, sub_neg_eq_add, neg_mul, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hlog :
      Real.log (1 - Common.thermalOccupation .fermion ε β i) =
        -Real.log (1 + Real.exp (-β * ε i)) := by
    rw [hf, one_sub_div hden, add_sub_cancel_right, one_div, Real.log_inv]
  rw [Real.negMulLog, Real.negMulLog, hlog, hf,
    Real.log_div (Real.exp_ne_zero _) hden, Real.log_exp]
  ring

variable [Fintype Mode]

/-- File-local classical decidable equality, kept out of public theorem signatures. -/
local instance instDecidableEqFreeEntropy : DecidableEq Mode := Classical.decEq Mode

private theorem log_eigenbasisPartitionFunction_fermionEnergy_eq_sum
    (ε : Mode → ℝ) (β : ℝ) :
    Real.log (eigenbasisPartitionFunction (fermionEnergy ε) β) =
      ∑ i, Real.log (1 + Real.exp (-β * ε i)) := by
  have h := grandCanonicalPartitionFunction_eq_prod ε β 0
  rw [Common.grandCanonicalPartitionFunction_eq_shifted] at h
  change eigenbasisPartitionFunction (fermionEnergy (fun i => ε i - 0)) β = _ at h
  simp only [sub_zero] at h
  rw [h]
  simpa using
    (Real.log_prod
      (s := (Finset.univ : Finset Mode))
      (f := fun i => 1 + Real.exp (-β * ε i))
      (fun i _ => ne_of_gt (by positivity)))

/-- The free-fermion Gibbs mean energy is the mode-energy sum weighted by Fermi–Dirac occupations. -/
theorem eigenbasisGibbsEnergyExpectation_fermionEnergy_eq_sum_fermiDirac
    (ε : Mode → ℝ) (β : ℝ) :
    eigenbasisGibbsEnergyExpectation (fermionEnergy ε) β =
      ∑ i, ε i * Common.thermalOccupation .fermion ε β i := by
  let : LinearOrder Mode :=
    LinearOrder.lift' (Fintype.equivFin Mode) (Fintype.equivFin Mode).injective
  have hmode (i : Mode) :
      (∑ n : Occupation Mode, if i ∈ n then eigenbasisGibbsProbability (fermionEnergy ε) β n
        else 0) = Common.thermalOccupation .fermion ε β i := by
    apply Complex.ofReal_injective
    have h := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β 0 i i
    rw [← Module.End.mul_eq_comp, create_comp_annihilate_eq_numberOperator,
      Common.finiteGibbsExpectation_eq_sum, funext (Common.grandCanonicalEnergy_eq_shifted
        (Config := Occupation Mode) ε 0)] at h
    simpa [apply_ite Complex.ofReal, numberOperator,
      Common.matrixCoeff_diagonalOperator, mul_ite] using! h
  rw [eigenbasisGibbsEnergyExpectation, tsum_fintype]
  simp_rw [← hmode, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Mode))]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [fermionEnergy_eq_sum, mul_ite, ← Finset.sum_mul, mul_comm]

/-- The full-occupation-space finite fermionic grand-canonical Gibbs entropy is the
sum of binary entropies for occupations at the effective energy `ε - μ`.
This uses the generic pure-point Gibbs density state directly, without a second finite
fermionic density constructor. It does not assert a fixed-particle-number canonical entropy. -/
theorem vonNeumannEntropy_finiteGrandCanonicalGibbs_toReal_eq_sum_fermiDirac
    (ε : Mode → ℝ) (β μ : ℝ) :
    (vonNeumannEntropy
      (eigenbasisGibbsDensityOperator
        (Common.finiteHilbertBasis (Config := Occupation Mode))
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        (eigenbasisGibbsSummable_of_finite
          (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β))).toReal =
      ∑ i, (Real.negMulLog (Common.thermalOccupation .fermion (fun j => ε j - μ) β i) +
        Real.negMulLog (1 - Common.thermalOccupation .fermion (fun j => ε j - μ) β i)) := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
      fermionEnergy ξ := by
    funext n
    exact Common.grandCanonicalEnergy_eq_shifted ε μ n
  rw [hE]
  have hIntegrable : EigenbasisGibbsEnergyIntegrable (fermionEnergy ξ) β :=
    Summable.of_finite
  rw [(vonNeumannEntropy_eigenbasisGibbsDensityOperator
    (Common.finiteHilbertBasis (Config := Occupation Mode))
    (fermionEnergy ξ) β
    (eigenbasisGibbsSummable_of_finite (fermionEnergy ξ) β) hIntegrable).2,
    eigenbasisGibbsEnergyExpectation_fermionEnergy_eq_sum_fermiDirac,
    log_eigenbasisPartitionFunction_fermionEnergy_eq_sum]
  simp only [binaryEntropy_fermiDiracOccupation, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc, ξ]

end
end Fermionic
end SecondQuantization
