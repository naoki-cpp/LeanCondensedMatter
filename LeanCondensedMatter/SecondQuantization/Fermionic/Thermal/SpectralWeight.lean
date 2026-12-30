import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Gibbs
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.FiniteHilbertCreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyDensity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Fermionic spectral weights and one-body density

Finite matrix versions of the spectral sum rules in
[Tafuri et al., Eqs. (6.270), (6.272)](https://arxiv.org/pdf/2507.09229#page=213).
Each transition carries its integrated weight in the convention `A(ω) dω/(2π)`.
The reference Hamiltonian acts on the full Fock space and may include interactions.
For a grand-canonical state use the energies of `K = H − μN` throughout.
-/

namespace SecondQuantization.Fermionic

open QuantumTheory QuantumTheory.LinearResponse
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {Mode ι : Type*} [LinearOrder Mode] [Fintype Mode]
variable {K : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode))}
variable (data : EnergyEigenbasisLehmannData K ι)

/-- The anticommutator weight at energy `Eₙ − Eₘ`, with `vᵢ = ⟨m|cᵢ|n⟩`. -/
def spectralWeight (mn : ι × ι) : Matrix Mode Mode ℂ :=
  let v := fun i => inner ℂ (data.basis mn.1) (finiteHilbertAnnihilate i (data.basis mn.2))
  (data.probability mn.1 + data.probability mn.2) • Matrix.vecMulVec v (star v)

theorem spectralWeight_nonneg (mn : ι × ι) : 0 ≤ spectralWeight data mn :=
  Matrix.nonneg_iff_posSemidef.mpr <|
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (add_nonneg (data.probability_nonneg mn.1) (data.probability_nonneg mn.2))

private theorem spectralWeight_apply (mn : ι × ι) (i j : Mode) :
    spectralWeight data mn i j =
      ((data.probability mn.1 + data.probability mn.2 : ℝ) : ℂ) *
        (inner ℂ (data.basis mn.1) (finiteHilbertAnnihilate i (data.basis mn.2)) *
         inner ℂ (data.basis mn.2) (finiteHilbertCreate j (data.basis mn.1))) := by
  simp only [spectralWeight, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul,
    Pi.star_apply, Complex.star_def, inner_conj_symm, ← star_finiteHilbertAnnihilate,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

variable [Fintype ι]

private theorem sum_reverseWeight (i j : Mode) :
    (∑ mn : ι × ι, eigenbasisForwardWeight K data
      (finiteHilbertCreate j) (finiteHilbertAnnihilate i) mn.swap) =
        oneBodyDensityMatrix (eigenbasisDensityOperator K data) i j := by
  rw [oneBodyDensityMatrix, Matrix.of_apply, eigenbasisExpectation_mul_eq_tsum, tsum_fintype]
  exact Equiv.sum_comp (Equiv.prodComm ι ι) _

/-- The total spectral weight is the identity for every diagonal ensemble. -/
theorem sum_spectralWeight : ∑ mn : ι × ι, spectralWeight data mn = 1 := by
  apply Matrix.ext
  intro i j
  have h (mn : ι × ι) : spectralWeight data mn i j =
      eigenbasisForwardWeight K data (finiteHilbertAnnihilate i) (finiteHilbertCreate j) mn +
      eigenbasisForwardWeight K data (finiteHilbertCreate j) (finiteHilbertAnnihilate i) mn.swap := by
    simp only [spectralWeight_apply, eigenbasisForwardWeight, Prod.swap, Complex.ofReal_add]
    ring
  have hf := eigenbasisExpectation_mul_eq_tsum K data (finiteHilbertAnnihilate i) (finiteHilbertCreate j)
  rw [tsum_fintype, expectation_annihilate_create] at hf
  simp only [Matrix.sum_apply, h, Finset.sum_add_distrib]
  rw [← hf, sum_reverseWeight, Matrix.sub_apply, sub_add_cancel]

/-- The Fermi-weighted spectral sum recovers the full Gibbs one-body density.
Detailed balance also covers zero energy gaps and `β = 0`. -/
theorem oneBodyDensityMatrix_gibbsState_eq_sum_spectralWeight (β : ℝ)
    (hp : ∀ i, data.probability i = eigenbasisGibbsProbability data.energy β i) :
    oneBodyDensityMatrix (gibbsState K.hamiltonian β) =
      ∑ mn : ι × ι, Common.thermalOccupation .fermion (fun x : ℝ => x) β
        (data.energy mn.2 - data.energy mn.1) • spectralWeight data mn := by
  rw [gibbsState_eq_eigenbasisDensityOperator K data β hp]
  apply Matrix.ext
  intro i j
  rw [← sum_reverseWeight data i j, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m, n⟩ _
  have h : Common.thermalOccupation .fermion (fun x : ℝ => x) β (data.energy n - data.energy m) *
      (data.probability m + data.probability n) = data.probability n := by
    simp only [Common.thermalOccupation, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one, sub_neg_eq_add]
    rw [hp m, hp n, eigenbasisGibbsProbability_eq_exp_gap_mul data.energy β n m,
      ← add_one_mul, mul_comm (data.energy n - data.energy m) β, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [Matrix.smul_apply, spectralWeight_apply, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, h]
  simp only [eigenbasisForwardWeight, Prod.swap]
  ring

end
end SecondQuantization.Fermionic
