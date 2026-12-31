import LeanCondensedMatter.Models.MassiveDirac.Model.Berry.Occupation
import LeanCondensedMatter.QuantumTheory.TwoBand

set_option linter.style.header false

/-!
# Clean radial integral of the massive-Dirac Bastin pair limit

The isolated interband pole contributes `−2πe² Ωₙ(p)`. Strict occupation weights the signed
band energy in the finite shell. No Fock-space construction, conductivity prefactor, or
interchange of limits is needed to define these clean spectral quantities.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand

noncomputable section

/-- Real coefficient of the isolated interband Bastin pole, before physical normalization. -/
def cleanInterbandBastinPairLimitDensity
    (band : TwoBand) (e v m px py : ℝ) : ℝ :=
  -2 * Real.pi * (e ^ 2 * berryCurvature band v m px py)

/-- Radial positive-energy-coordinate density obtained from the clean local Bastin-pair profile.
The Berry part is exactly `radialBerryEnergyDensity`; the factor `-2π e²` is the local pair limit
proved upstream. -/
def cleanInterbandBastinPairRadialEnergyDensity
    (band : TwoBand) (e m energy : ℝ) : ℝ :=
  (-2 * Real.pi * e ^ 2) * radialBerryEnergyDensity band m energy

/-- Clean interband Bastin-pair weight accumulated over one finite radial energy shell. -/
def cleanInterbandBastinPairEnergyShellIntegral
    (band : TwoBand) (e m energy₀ energy₁ : ℝ)
    (ha : 0 < energy₀ ∨ m = 0) (hab : energy₀ ≤ energy₁) : ℝ :=
  have _hi := (intervalIntegrable_radialBerryEnergyDensity band m energy₀ energy₁ ha hab).const_mul
    (-2 * Real.pi * e ^ 2)
  ∫ energy in energy₀..energy₁,
    cleanInterbandBastinPairRadialEnergyDensity band e m energy

/-- Radial integration of the clean pair profile factors into `-2π e²` times the corresponding
Berry shell weight. -/
theorem cleanInterbandBastinPairEnergyShellIntegral_eq
    (band : TwoBand) (e m energy₀ energy₁ : ℝ)
    (ha : 0 < energy₀ ∨ m = 0) (hab : energy₀ ≤ energy₁) :
    cleanInterbandBastinPairEnergyShellIntegral band e m energy₀ energy₁ ha hab =
      (-2 * Real.pi * e ^ 2) * energyShellBerryWeight band m energy₀ energy₁ ha hab := by
  unfold cleanInterbandBastinPairEnergyShellIntegral
    cleanInterbandBastinPairRadialEnergyDensity energyShellBerryWeight
  rw [intervalIntegral.integral_const_mul]

/-- Strictly occupied clean Bastin-pair weight on the fixed positive-energy interval `[|m|, Λ]`.
Occupation acts on the signed band energy. This is a clean spectral weight, not a joint limit. -/
def zeroTemperatureOccupiedCleanInterbandBastinPairCutoff
    (e m fermiEnergy Λ : ℝ) : ℝ :=
  if hΛ : |m| ≤ Λ then
    ∑ band : TwoBand,
      have _hi := (intervalIntegrable_occupiedBerryDensity band m fermiEnergy Λ hΛ).const_mul
        (-2 * Real.pi * e ^ 2)
      ∫ ε in |m|..Λ,
        (-2 * Real.pi * e ^ 2) * zeroTemperatureOccupiedRadialBerryEnergyDensity band m fermiEnergy ε
  else 0

/-- The occupied clean Bastin-pair weight has the same cutoff and occupation as the Berry integral. -/
theorem zeroTemperatureOccupiedCleanInterbandBastinPairCutoff_eq
    (e m fermiEnergy Λ : ℝ) :
    zeroTemperatureOccupiedCleanInterbandBastinPairCutoff e m fermiEnergy Λ =
      (-2 * Real.pi * e ^ 2) *
        zeroTemperatureOccupiedBerryWeightCutoff m fermiEnergy Λ := by
  unfold zeroTemperatureOccupiedCleanInterbandBastinPairCutoff zeroTemperatureOccupiedBerryWeightCutoff
  by_cases hΛ : |m| ≤ Λ
  · rw [dite_eq_left hΛ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro band _
    have hi := intervalIntegrable_occupiedBerryDensity band m fermiEnergy Λ hΛ
    have _hw := hi.const_mul (-2 * Real.pi * e ^ 2)
    simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_left hΛ, intervalIntegral.integral_const_mul]
  · simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_right hΛ, Finset.sum_const_zero, mul_zero]

end

end QuantumTheory.Models.MassiveDirac
