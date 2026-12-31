import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisEntropy
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.BoltzmannSummability
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Completed.BlochDeDominicis
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Grand-canonical entropy of finite free fermions

For the full Fock-space Gibbs state of `K = H - μ N`, the dimensionless
von Neumann entropy `S = β ⟨K⟩ + log Ξ` is a sum of binary mode entropies
(Dierckx, Fannes and Pogorzelska, §4.1, Prop. 4, diagonal symbol).
This is not the entropy of a fixed-`N` sector.
-/

namespace SecondQuantization.Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

private theorem binaryEntropy_fermiDiracOccupation
    (ε : Mode → ℝ) (β : ℝ) (i : Mode) :
    Real.negMulLog (Common.thermalOccupation .fermion ε β i) +
        Real.negMulLog (1 - Common.thermalOccupation .fermion ε β i) =
      (β * ε i) * Common.thermalOccupation .fermion ε β i +
        Real.log (1 + Real.exp (-β * ε i)) := by
  have hpos : 0 < 1 + Real.exp (-β * ε i) := by positivity
  have hden := hpos.ne'
  have hf : Common.thermalOccupation .fermion ε β i =
      Real.exp (-β * ε i) / (1 + Real.exp (-β * ε i)) := by
    simp only [Common.thermalOccupation, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one, sub_neg_eq_add, neg_mul, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hratio := div_pos (Real.exp_pos (-β * ε i)) hpos
  have _hfpos : 0 < Common.thermalOccupation .fermion ε β i := hf.symm ▸ hratio
  have hcomp : 1 - Common.thermalOccupation .fermion ε β i =
      (1 + Real.exp (-β * ε i))⁻¹ := by
    rw [hf, one_sub_div hden, add_sub_cancel_right, one_div]
  have _hcomp : 0 < 1 - Common.thermalOccupation .fermion ε β i :=
    hcomp.symm ▸ inv_pos.mpr hpos
  have hlog :
      Real.log (1 - Common.thermalOccupation .fermion ε β i) =
        -Real.log (1 + Real.exp (-β * ε i)) := by
    rw [hcomp, Real.log_inv]
  rw [Real.negMulLog, Real.negMulLog, hlog, hf,
    Real.log_div (Real.exp_ne_zero _) hden, Real.log_exp]
  generalize Real.exp (-β * ε i) / (1 + Real.exp (-β * ε i)) = p
  ring

variable [Fintype Mode]

/-- File-local classical decidable equality, kept out of public theorem signatures. -/
local instance instDecidableEqGrandCanonicalEntropy : DecidableEq Mode := Classical.decEq Mode

/-- The free-fermion Gibbs mean energy is the mode-energy sum weighted by Fermi–Dirac occupations. -/
theorem eigenbasisGibbsEnergyExpectation_fermionEnergy_eq_sum_fermiDirac
    (ε : Mode → ℝ) (β : ℝ) :
    eigenbasisGibbsEnergyExpectation (fermionEnergy ε) β
      (eigenbasisGibbsSummable_of_finite _ _) Summable.of_finite =
      ∑ i, ε i * Common.thermalOccupation .fermion ε β i := by
  have hmode (i : Mode) :
      (∑ n : Occupation Mode, if i ∈ n then eigenbasisGibbsProbability (fermionEnergy ε) β n
        else 0) = Common.thermalOccupation .fermion ε β i := by
    simpa only [tsum_fintype, funext (Common.grandCanonicalEnergy_eq_shifted
      (Config := Occupation Mode) ε 0), sub_zero, fermionEnergy] using!
      (hasSum_grandCanonicalGibbsProbability_occupation ε β 0
        (eigenbasisGibbsSummable_of_finite _ _) i).tsum_eq
  unfold eigenbasisGibbsEnergyExpectation
  rw [tsum_fintype]
  simp_rw [← hmode, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Mode))]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [fermionEnergy_eq_sum, mul_ite, ← Finset.sum_mul, mul_comm]

/-- Each binary entropy uses the Fermi–Dirac occupation at `εᵢ - μ`. -/
theorem vonNeumannEntropy_finiteGrandCanonicalGibbs_toReal_eq_sum_fermiDirac
    (ε : Mode → ℝ) (β μ : ℝ) :
    (vonNeumannEntropy
      (eigenbasisGibbsDensityOperator
        (EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        (eigenbasisGibbsSummable_of_finite
          (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β))).toReal =
      ∑ i, (Real.negMulLog (Common.thermalOccupation .fermion (fun j => ε j - μ) β i) +
        Real.negMulLog (1 - Common.thermalOccupation .fermion (fun j => ε j - μ) β i)) := by
  let K := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  have hΞ : eigenbasisPartitionFunction K β = ∏ i, (1 + Real.exp (-β * (ε i - μ))) :=
    grandCanonicalPartitionFunction_eq_prod ε β μ
  have _hZ := eigenbasisPartitionFunction_pos K β (eigenbasisGibbsSummable_of_finite K β)
  have _hprod : 0 < ∏ i, (1 + Real.exp (-β * (ε i - μ))) := hΞ ▸ _hZ
  rw [(vonNeumannEntropy_eigenbasisGibbsDensityOperator
    (EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis K β
    (eigenbasisGibbsSummable_of_finite K β) Summable.of_finite).2,
    hΞ, Real.log_prod (s := Finset.univ) (f := fun i => 1 + Real.exp (-β * (ε i - μ)))
      (fun _ _ => ne_of_gt (by positivity))]
  have hK : K = fermionEnergy (fun i => ε i - μ) :=
    funext (Common.grandCanonicalEnergy_eq_shifted (Config := Occupation Mode) ε μ)
  rw [hK, eigenbasisGibbsEnergyExpectation_fermionEnergy_eq_sum_fermiDirac]
  simp only [binaryEntropy_fermiDiracOccupation, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end
end SecondQuantization.Fermionic
