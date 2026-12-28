import LeanCondensedMatter.Transport.FiniteConductivityTable

set_option linter.style.header false

/-!
# Fixed-rate Lehmann and conductivity benchmark for the two-site dimer

The one-particle sector of the unit-hopping dimer has bonding/antibonding energies `(-1,+1)`,
ground-state occupations `(1,0)`, and oriented current matrix elements `i` and `-i`.
For unit `ℏ`, the two ordered transitions give `χ_JJ = 4 / (z² + 4)` where `z = η - iω`.
The ground-state Peierls contact is `-1`, and the electric-field normalization at unit volume
is `-1 / z`. Thus `σ = z / (z² + 4)` for `η ≠ 0`.

Kubo (1957), §2, Eqs. (2.22b)–(2.24b), gives the commutator and adiabatic transform;
here the switching rate is kept fixed, and the lattice Peierls contact is supplied separately.
In particular, `ω = 0`, `η = 1` is a finite-rate benchmark, not a DC or zero-broadening limit.
-/

namespace SecondQuantization
namespace Fermionic
namespace Validation

open QuantumTheory.LinearResponse QuantumTheory.Transport

noncomputable section

/-- Current matrix elements of the unit-hopping dimer in the ordered energy basis
`(|bonding⟩, |antibonding⟩)` with energies `(-1,+1)`.

The diagonal elements vanish, while `J₋₊ = i` and `J₊₋ = -i`. -/
def twoSiteDimerEnergyBasisCurrent (m n : Fin 2) : ℂ :=
  if m = n then 0 else if m = 0 then Complex.I else -Complex.I

/-- Scalar Lehmann data for the one-particle sector of the unit-hopping two-site dimer in its
energy basis, with the lower level fully occupied and the upper level empty. -/
def twoSiteDimerGroundStateLehmannTable : FiniteLehmannTable (Fin 2) where
  energy := fun n => if n = 0 then -1 else 1
  probability := fun n => if n = 0 then 1 else 0
  matrixA := twoSiteDimerEnergyBasisCurrent
  matrixB := twoSiteDimerEnergyBasisCurrent

/-- Unit positive physical volume used by the exact benchmark. -/
def twoSiteDimerUnitVolume : PositiveVolume where
  volume := 1
  volume_pos := by norm_num

/-- Complete scalar conductivity input for the unit-hopping one-particle dimer ground state.

The contact value `-1` is the ground-state expectation of the unit-hopping Peierls contact, which
coincides with the hopping Hamiltonian in this sector. -/
def twoSiteDimerGroundStateConductivityTable : FiniteConductivityTable (Fin 2) where
  lehmann := twoSiteDimerGroundStateLehmannTable
  contact := -1

@[simp]
theorem twoSiteDimerGroundStateLehmannTable_energy_zero :
    twoSiteDimerGroundStateLehmannTable.energy 0 = -1 := rfl

@[simp]
theorem twoSiteDimerGroundStateLehmannTable_energy_one :
    twoSiteDimerGroundStateLehmannTable.energy 1 = 1 := rfl

@[simp]
theorem twoSiteDimerGroundStateLehmannTable_probability_zero :
    twoSiteDimerGroundStateLehmannTable.probability 0 = 1 := rfl

@[simp]
theorem twoSiteDimerGroundStateLehmannTable_probability_one :
    twoSiteDimerGroundStateLehmannTable.probability 1 = 0 := rfl

@[simp]
theorem twoSiteDimerEnergyBasisCurrent_diag (n : Fin 2) :
    twoSiteDimerEnergyBasisCurrent n n = 0 := by
  simp [twoSiteDimerEnergyBasisCurrent]

@[simp]
theorem twoSiteDimerEnergyBasisCurrent_zero_one :
    twoSiteDimerEnergyBasisCurrent 0 1 = Complex.I := rfl

@[simp]
theorem twoSiteDimerEnergyBasisCurrent_one_zero :
    twoSiteDimerEnergyBasisCurrent 1 0 = -Complex.I := rfl

@[simp]
theorem twoSiteDimerGroundStateTransitionWeight_zero_one :
    (finiteLehmannTableTransitionData 1
        twoSiteDimerGroundStateLehmannTable (0, 1)).weight = Complex.I := by
  norm_num [finiteLehmannTableTransitionData,
    orderedLehmannTransitionWeight, twoSiteDimerGroundStateLehmannTable,
    twoSiteDimerEnergyBasisCurrent]

@[simp]
theorem twoSiteDimerGroundStateTransitionWeight_one_zero :
    (finiteLehmannTableTransitionData 1
        twoSiteDimerGroundStateLehmannTable (1, 0)).weight = -Complex.I := by
  norm_num [finiteLehmannTableTransitionData,
    orderedLehmannTransitionWeight, twoSiteDimerGroundStateLehmannTable,
    twoSiteDimerEnergyBasisCurrent]

/-- The benchmark contact expectation equals the occupied bonding-state energy. -/
theorem twoSiteDimerGroundState_contact_eq_groundEnergy :
    twoSiteDimerGroundStateConductivityTable.contact =
      twoSiteDimerGroundStateConductivityTable.lehmann.energy 0 := by
  simp [twoSiteDimerGroundStateConductivityTable]

/-- Common complex fixed-rate variable `z = η - iω` for the unit dimer. -/
def twoSiteDimerComplexRate (omega eta : ℝ) : ℂ :=
  (eta : ℂ) - Complex.I * (omega : ℂ)

/-- Denominator `z² + 4` of the closed unit-dimer current response. -/
def twoSiteDimerFrequencyDenominator (omega eta : ℝ) : ℂ :=
  twoSiteDimerComplexRate omega eta ^ 2 + 4

/-- The closed response denominator factors into the two physical transition denominators. -/
theorem twoSiteDimerFrequencyDenominator_eq_transitionProduct
    (omega eta : ℝ) :
    twoSiteDimerFrequencyDenominator omega eta =
      lehmannDenominator 1 omega eta (-2) *
        lehmannDenominator 1 omega eta 2 := by
  apply Complex.ext <;>
    simp [twoSiteDimerFrequencyDenominator, twoSiteDimerComplexRate,
      lehmannDenominator, pow_two] <;> ring

/-- Closed finite-frequency current-current Lehmann response of the unit-hopping dimer:
`χ_JJ = 4 / ((η - iω)² + 4)` at every nonzero switching rate. -/
theorem twoSiteDimerGroundState_lehmannResponse_frequency
    (omega eta : ℝ) (heta : eta ≠ 0) :
    finiteLehmannTableResponse 1 omega eta twoSiteDimerGroundStateLehmannTable =
      4 * (twoSiteDimerFrequencyDenominator omega eta)⁻¹ := by
  classical
  have hminus := lehmannDenominator_ne_zero 1 omega eta (-2) heta
  have hplus := lehmannDenominator_ne_zero 1 omega eta 2 heta
  have hgapMinus : ((-1 : ℝ) - 1) = -2 := by norm_num
  have hgapPlus : ((1 : ℝ) + 1) = 2 := by norm_num
  unfold finiteLehmannTableResponse
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, LehmannTransitionData.frequencyTerm,
    finiteLehmannTableTransitionData_energyGap,
    twoSiteDimerGroundStateLehmannTable_energy_zero, sub_neg_eq_add,
    twoSiteDimerGroundStateLehmannTable_energy_one, orderedLehmannEnergyGap,
    twoSiteDimerGroundStateTransitionWeight_zero_one,
    twoSiteDimerGroundStateTransitionWeight_one_zero,
    finiteLehmannTableTransitionData_weight_diag, sub_self]
  simp only [lehmannTerm, Complex.simplePoleFinitePart_zero, zero_add, add_zero]
  rw [hgapMinus, hgapPlus, Complex.simplePoleFinitePart_eq_div _ _ hminus,
    Complex.simplePoleFinitePart_eq_div _ _ hplus]
  simp only [div_eq_mul_inv]
  rw [twoSiteDimerFrequencyDenominator_eq_transitionProduct]
  field_simp [hminus, hplus]
  apply Complex.ext
  · simp [lehmannDenominator]
    ring
  · simp [lehmannDenominator]

/-- For unit volume, the electric-field normalization is `-1 / (η - iω)`. -/
theorem twoSiteDimerUnitVolume_normalization_frequency
    (omega eta : ℝ) :
    finiteVolumeConductivityNormalization twoSiteDimerUnitVolume omega eta =
      -(twoSiteDimerComplexRate omega eta)⁻¹ := by
  have hfactor :
      adiabaticElectricFieldFactor omega eta =
        -twoSiteDimerComplexRate omega eta := by
    unfold adiabaticElectricFieldFactor twoSiteDimerComplexRate
    ring
  unfold finiteVolumeConductivityNormalization
  rw [hfactor]
  simp [twoSiteDimerUnitVolume]

/-- Closed unit-volume finite-rate electrical conductivity of the unit-hopping dimer:

`σ(ω,η) = (η - iω) / ((η - iω)² + 4)`.

The proof keeps the Lehmann current response, Peierls contact `-1`, and electric-field
normalization as the existing public definitions and simplifies them only at the final scalar step. -/
theorem twoSiteDimerGroundState_conductivity_frequency
    (omega eta : ℝ) (heta : eta ≠ 0) :
    finiteConductivityTableValue twoSiteDimerUnitVolume 1 omega eta
        twoSiteDimerGroundStateConductivityTable =
      twoSiteDimerComplexRate omega eta *
        (twoSiteDimerFrequencyDenominator omega eta)⁻¹ := by
  have hz : twoSiteDimerComplexRate omega eta ≠ 0 := by
    intro hzero
    have hre : eta = 0 := by
      simpa [twoSiteDimerComplexRate] using congrArg Complex.re hzero
    exact heta hre
  have hden : twoSiteDimerFrequencyDenominator omega eta ≠ 0 := by
    rw [twoSiteDimerFrequencyDenominator_eq_transitionProduct]
    exact mul_ne_zero
      (lehmannDenominator_ne_zero 1 omega eta (-2) heta)
      (lehmannDenominator_ne_zero 1 omega eta 2 heta)
  unfold finiteConductivityTableValue
  change
    (finiteLehmannTableResponse 1 omega eta twoSiteDimerGroundStateLehmannTable + (-1 : ℂ)) *
        finiteVolumeConductivityNormalization twoSiteDimerUnitVolume omega eta = _
  rw [twoSiteDimerGroundState_lehmannResponse_frequency omega eta heta,
    twoSiteDimerUnitVolume_normalization_frequency]
  field_simp [hz, hden]
  unfold twoSiteDimerFrequencyDenominator
  ring

/-- At zero driving frequency and the fixed switching rate `η = 1`, the dimer's current-current
response is exactly `4/5`. -/
theorem twoSiteDimerGroundState_lehmannResponse_zero_one :
    finiteLehmannTableResponse 1 0 1 twoSiteDimerGroundStateLehmannTable =
      (4 : ℂ) / 5 := by
  rw [twoSiteDimerGroundState_lehmannResponse_frequency 0 1 one_ne_zero]
  norm_num [twoSiteDimerFrequencyDenominator, twoSiteDimerComplexRate, div_eq_mul_inv]

/-- At the same fixed-rate point, the unit-volume conductivity including the contact term is
exactly `1/5`. -/
theorem twoSiteDimerGroundState_conductivity_zero_one :
    finiteConductivityTableValue twoSiteDimerUnitVolume 1 0 1
        twoSiteDimerGroundStateConductivityTable = (1 : ℂ) / 5 := by
  rw [twoSiteDimerGroundState_conductivity_frequency 0 1 one_ne_zero]
  norm_num [twoSiteDimerFrequencyDenominator, twoSiteDimerComplexRate, div_eq_mul_inv]

end
end Validation
end Fermionic
end SecondQuantization
