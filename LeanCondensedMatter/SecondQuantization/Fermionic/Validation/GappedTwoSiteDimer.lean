import LeanCondensedMatter.SecondQuantization.Fermionic.Validation.TwoSiteDimerLehmann
import LeanCondensedMatter.SecondQuantization.Fermionic.Validation.TwoSiteDimerOperatorBridge
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Gapped two-site conductivity benchmark

This module adds an onsite-imbalanced two-site model to the exact finite-conductivity validation
stack. Starting from the existing hopping dimer, add the one-particle diagonal term

```text
Δ (|0⟩⟨0| - |1⟩⟨1|).
```

At unit hopping and `Δ = 3/4`, the one-particle Hamiltonian is

```text
[[ 3/4, 1   ],
 [ 1,  -3/4 ]]
```

with exact eigenvalues `(-5/4,+5/4)` and unnormalized eigenvectors `(1,-2)` and `(2,1)`.
Both eigenvectors have squared norm `5`, so the normalized Peierls-current matrix elements are
`±i`. The occupied-state Peierls-contact expectation is `-4/5`. At the fixed-rate point
`ω = 0`, `η = 1`, the two-level Lehmann response is `20/29` and the canonical finite conductivity
is `16/145`. The same conductivity is evaluated independently from the explicit two-transition
Kubo/Lehmann expression.

No zero-broadening, DC, thermodynamic, disorder, or numerical limit is taken.
-/

namespace SecondQuantization
namespace Fermionic
namespace Validation

open _root_.SecondQuantization.Fermionic.Lattice
open QuantumTheory.LinearResponse QuantumTheory.Transport

noncomputable section

/-- Two-site hopping Hamiltonian with an additional real onsite imbalance `±gap`. -/
noncomputable def twoSiteGappedHamiltonian (t : ℂ) (gap : ℝ) :
    TwoSiteHilbertFock →L[ℂ] TwoSiteHilbertFock :=
  twoSiteDimerHamiltonian t +
    (gap : ℂ) •
      (boundedOneBodyOperator (Finsupp.matrixUnit (0 : TwoSite) 0) -
        boundedOneBodyOperator (Finsupp.matrixUnit (1 : TwoSite) 1))

private theorem twoSiteGappedHamiltonian_apply_site_zero (t : ℂ) (gap : ℝ) :
    twoSiteGappedHamiltonian t gap (twoSiteDimerSiteState 0) =
      (gap : ℂ) • twoSiteDimerSiteState 0 + t • twoSiteDimerSiteState 1 := by
  have h01 : (0 : TwoSite) ≠ 1 := by decide
  simp only [twoSiteGappedHamiltonian, twoSiteDimerHamiltonian, twoSiteDimerSiteState,
    add_apply, sub_apply, smul_apply, boundedOneBodyMatrixUnit_apply_singleton,
    eq_self, ite_true, h01, ite_false, smul_zero, add_zero, sub_zero]
  exact add_comm _ _

private theorem twoSiteGappedHamiltonian_apply_site_one (t : ℂ) (gap : ℝ) :
    twoSiteGappedHamiltonian t gap (twoSiteDimerSiteState 1) =
      star t • twoSiteDimerSiteState 0 - (gap : ℂ) • twoSiteDimerSiteState 1 := by
  have h10 : (1 : TwoSite) ≠ 0 := by decide
  simp only [twoSiteGappedHamiltonian, twoSiteDimerHamiltonian, twoSiteDimerSiteState,
    add_apply, sub_apply, smul_apply, boundedOneBodyMatrixUnit_apply_singleton,
    eq_self, ite_true, h10, ite_false, smul_zero, zero_add, zero_sub, smul_neg]
  rw [sub_eq_add_neg]

/-- Lower eigenstate of the exact benchmark before normalization. -/
noncomputable def twoSiteGappedBenchmarkGroundState : TwoSiteHilbertFock :=
  twoSiteDimerSiteState 0 - (2 : ℂ) • twoSiteDimerSiteState 1

/-- Upper eigenstate of the exact benchmark before normalization. -/
noncomputable def twoSiteGappedBenchmarkExcitedState : TwoSiteHilbertFock :=
  (2 : ℂ) • twoSiteDimerSiteState 0 + twoSiteDimerSiteState 1

/-- The benchmark Hamiltonian at unit hopping and onsite imbalance `3/4` has lower energy `-5/4`. -/
theorem twoSiteGappedBenchmark_ground_eigenvector :
    twoSiteGappedHamiltonian 1 (3 / 4) twoSiteGappedBenchmarkGroundState =
      ((-5 : ℂ) / 4) • twoSiteGappedBenchmarkGroundState := by
  rw [twoSiteGappedBenchmarkGroundState, map_sub, map_smul,
    twoSiteGappedHamiltonian_apply_site_zero,
    twoSiteGappedHamiltonian_apply_site_one]
  norm_num
  module

/-- The benchmark Hamiltonian at unit hopping and onsite imbalance `3/4` has upper energy `5/4`. -/
theorem twoSiteGappedBenchmark_excited_eigenvector :
    twoSiteGappedHamiltonian 1 (3 / 4) twoSiteGappedBenchmarkExcitedState =
      ((5 : ℂ) / 4) • twoSiteGappedBenchmarkExcitedState := by
  rw [twoSiteGappedBenchmarkExcitedState, map_add, map_smul,
    twoSiteGappedHamiltonian_apply_site_zero,
    twoSiteGappedHamiltonian_apply_site_one]
  norm_num
  module

private theorem inner_twoSiteDimerSiteState (i j : TwoSite) :
    inner ℂ (twoSiteDimerSiteState i) (twoSiteDimerSiteState j) =
      if i = j then 1 else 0 := by
  unfold twoSiteDimerSiteState
  simpa [Common.finiteHilbertBasisState] using
    (orthonormal_iff_ite.mp
      (EuclideanSpace.basisFun (Occupation TwoSite) ℂ).orthonormal
      ({i} : Occupation TwoSite) ({j} : Occupation TwoSite))

/-- Exact scalar Lehmann data for the gapped benchmark in its two-state energy basis. -/
def twoSiteGappedBenchmarkLehmannTable : FiniteLehmannTable (Fin 2) where
  energy := fun n => if n = 0 then -5 / 4 else 5 / 4
  probability := fun n => if n = 0 then 1 else 0
  matrixA := twoSiteDimerEnergyBasisCurrent
  matrixB := twoSiteDimerEnergyBasisCurrent

/-- Complete canonical finite-conductivity input for the gapped benchmark. -/
def twoSiteGappedBenchmarkConductivityTable : FiniteConductivityTable (Fin 2) where
  lehmann := twoSiteGappedBenchmarkLehmannTable
  contact := (-4 : ℂ) / 5

/-- The table entry `J₋₊ = i` is the normalized Peierls-current matrix element. Both supplied
operator eigenvectors have squared norm `5`, so division by `5` exactly accounts for normalizing
both bra and ket. -/
theorem twoSiteGappedBenchmarkTable_current_zero_one_from_operator :
    inner ℂ twoSiteGappedBenchmarkGroundState
        (twoSiteDimerCurrent 1 twoSiteGappedBenchmarkExcitedState) / 5 =
      twoSiteGappedBenchmarkLehmannTable.matrixA 0 1 := by
  change _ = twoSiteDimerEnergyBasisCurrent 0 1
  rw [twoSiteDimerEnergyBasisCurrent_zero_one, twoSiteGappedBenchmarkGroundState,
    twoSiteGappedBenchmarkExcitedState, map_add, map_smul,
    twoSiteDimerCurrent_one_apply_site_zero, twoSiteDimerCurrent_one_apply_site_one]
  simp only [inner_sub_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_twoSiteDimerSiteState]
  norm_num [starRingEnd_apply]
  ring

/-- The reverse table entry `J₊₋ = -i` is likewise the normalized operator matrix element. -/
theorem twoSiteGappedBenchmarkTable_current_one_zero_from_operator :
    inner ℂ twoSiteGappedBenchmarkExcitedState
        (twoSiteDimerCurrent 1 twoSiteGappedBenchmarkGroundState) / 5 =
      twoSiteGappedBenchmarkLehmannTable.matrixA 1 0 := by
  change _ = twoSiteDimerEnergyBasisCurrent 1 0
  rw [twoSiteDimerEnergyBasisCurrent_one_zero, twoSiteGappedBenchmarkGroundState,
    twoSiteGappedBenchmarkExcitedState, map_sub, map_smul,
    twoSiteDimerCurrent_one_apply_site_zero, twoSiteDimerCurrent_one_apply_site_one]
  simp only [inner_add_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_twoSiteDimerSiteState]
  norm_num [starRingEnd_apply]
  ring

private theorem groundState_inner_self :
    inner ℂ twoSiteGappedBenchmarkGroundState twoSiteGappedBenchmarkGroundState = 5 := by
  simp only [twoSiteGappedBenchmarkGroundState, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_twoSiteDimerSiteState]
  norm_num [starRingEnd_apply]

private theorem groundState_inner_ne_zero :
    inner ℂ twoSiteGappedBenchmarkGroundState twoSiteGappedBenchmarkGroundState ≠ 0 := by
  rw [groundState_inner_self]
  norm_num

/-- The scalar-table contact is the normalized expectation derived from the concrete Peierls contact. -/
theorem twoSiteGappedBenchmarkTable_contact_from_operator :
    inner ℂ twoSiteGappedBenchmarkGroundState
        (twoSiteDimerContact 1 twoSiteGappedBenchmarkGroundState) /
      inner ℂ twoSiteGappedBenchmarkGroundState twoSiteGappedBenchmarkGroundState =
        twoSiteGappedBenchmarkConductivityTable.contact := by
  have _hd := groundState_inner_ne_zero
  change _ = (-4 : ℂ) / 5
  rw [groundState_inner_self, twoSiteDimerContact_one_eq_hamiltonian, twoSiteGappedBenchmarkGroundState,
    map_sub, map_smul, twoSiteDimerHamiltonian_one_apply_site_zero,
    twoSiteDimerHamiltonian_one_apply_site_one]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_twoSiteDimerSiteState]
  norm_num [starRingEnd_apply]

/-- Direct two-level Lehmann evaluation at the exact fixed-rate benchmark point. -/
theorem twoSiteGappedBenchmark_lehmannResponse_zero_one :
    finiteLehmannTableResponse 1 0 1 twoSiteGappedBenchmarkLehmannTable =
      (20 : ℂ) / 29 := by
  classical
  unfold finiteLehmannTableResponse
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, LehmannTransitionData.frequencyTerm,
    finiteLehmannTableTransitionData_energyGap,
    finiteLehmannTableTransitionData_weight_diag, sub_self]
  have _hm : 1 - Complex.I * (5 / 2) ≠ 0 := by norm_num [Complex.ext_iff]
  have _hp : 1 + Complex.I * (5 / 2) ≠ 0 := by norm_num [Complex.ext_iff]
  apply Complex.ext <;>
    norm_num [finiteLehmannTableTransitionData, orderedLehmannEnergyGap,
      orderedLehmannTransitionWeight, twoSiteGappedBenchmarkLehmannTable,
      twoSiteDimerEnergyBasisCurrent, lehmannTerm, Complex.simplePoleFinitePart_eq_div _ _ _hm,
      Complex.simplePoleFinitePart_eq_div _ _ _hp,
      div_eq_mul_inv, lehmannDenominator, Complex.normSq]

/-- Independent direct Kubo/Lehmann cross-check at `ω = 0`, `η = 1`, written from the two explicit
nonzero transitions and the operator-derived contact rather than through `FiniteConductivityTable`. -/
theorem twoSiteGappedBenchmark_directKuboLehmann_zero_one :
    (lehmannTerm 1 0 1 ((-5 / 4 : ℝ) - 5 / 4) Complex.I +
        lehmannTerm 1 0 1 ((5 / 4 : ℝ) - (-5 / 4)) (-Complex.I) +
        ((-4 : ℂ) / 5)) *
      finiteVolumeConductivityNormalization twoSiteDimerUnitVolume 0 1 (Or.inr one_ne_zero) =
        (16 : ℂ) / 145 := by
  have hz := twoSiteDimerComplexRate_ne_zero 0 1 (Or.inr one_ne_zero)
  rw [twoSiteDimerUnitVolume_normalization_frequency 0 1 (Or.inr one_ne_zero)]
  have _hm : 1 - Complex.I * (5 / 2) ≠ 0 := by norm_num [Complex.ext_iff]
  have _hp : 1 + Complex.I * (5 / 2) ≠ 0 := by norm_num [Complex.ext_iff]
  apply Complex.ext <;>
    norm_num [twoSiteDimerComplexRate, lehmannTerm, Complex.simplePoleFinitePart_eq_div _ _ _hm,
      Complex.simplePoleFinitePart_eq_div _ _ _hp,
      div_eq_mul_inv, lehmannDenominator, Complex.normSq]

/-- Exact nonzero-gap, nonzero-hopping conductivity benchmark at `ω = 0`, `η = 1`. -/
theorem twoSiteGappedBenchmark_conductivity_zero_one :
    finiteConductivityTableValue twoSiteDimerUnitVolume 1 0 1 (Or.inr one_ne_zero)
        twoSiteGappedBenchmarkConductivityTable = (16 : ℂ) / 145 := by
  unfold finiteConductivityTableValue
  change
    (finiteLehmannTableResponse 1 0 1 twoSiteGappedBenchmarkLehmannTable +
        ((-4 : ℂ) / 5)) *
      finiteVolumeConductivityNormalization twoSiteDimerUnitVolume 0 1 (Or.inr one_ne_zero) = (16 : ℂ) / 145
  have hz := twoSiteDimerComplexRate_ne_zero 0 1 (Or.inr one_ne_zero)
  rw [twoSiteGappedBenchmark_lehmannResponse_zero_one,
    twoSiteDimerUnitVolume_normalization_frequency 0 1 (Or.inr one_ne_zero)]
  norm_num [twoSiteDimerComplexRate]

end
end Validation
end Fermionic
end SecondQuantization
