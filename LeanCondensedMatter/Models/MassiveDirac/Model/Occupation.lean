import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature

set_option linter.style.header false

/-!
# Spectral occupation of the massive-Dirac bands

This module specializes the generic zero-temperature occupation and band-filling predicates to
the two-dimensional massive-Dirac dispersion. The Fermi radius and radial energy identities are
owned by `Model.FermiSurface`, independently of occupation or temperature.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- Massive-Dirac band energy regarded as a function on two-dimensional physical momentum. -/
def bandEnergyOnMomentum (v m : ℝ) (band : TwoBand) (p : ℝ × ℝ) : ℝ :=
  bandEnergy band v m p.1 p.2

/-- Any massive-Dirac lower band is filled when the Fermi energy is positive. -/
theorem lowerBand_isFilled_of_pos_fermiEnergy
    (v m fermiEnergy : ℝ) (hfermi : 0 < fermiEnergy) :
    IsFilledBand (bandEnergyOnMomentum v m) fermiEnergy .lower := by
  intro p
  simp only [bandEnergyOnMomentum, bandEnergy_lower]
  have henergy : 0 ≤ energy v m p.1 p.2 := Real.sqrt_nonneg _
  linarith

/-- Every lower-band state has unit zero-temperature occupation at positive Fermi energy. -/
theorem lowerBand_zeroTemperatureOccupation_eq_one
    (v m fermiEnergy : ℝ) (p : ℝ × ℝ) (hfermi : 0 < fermiEnergy) :
    zeroTemperatureOccupation fermiEnergy (bandEnergyOnMomentum v m .lower p) = 1 :=
  zeroTemperatureOccupation_eq_one_of_isFilledBand
    (bandEnergyOnMomentum v m) fermiEnergy .lower
    (lowerBand_isFilled_of_pos_fermiEnergy v m fermiEnergy hfermi) p

/-- Upper-band zero-temperature occupation is one exactly below the positive-energy Fermi surface. -/
theorem upperBand_zeroTemperatureOccupation_eq_one_iff
    (v m fermiEnergy : ℝ) (p : ℝ × ℝ) :
    zeroTemperatureOccupation fermiEnergy (bandEnergyOnMomentum v m .upper p) = 1 ↔
      energy v m p.1 p.2 < fermiEnergy := by
  rw [zeroTemperatureOccupation_eq_one_iff]
  simp [bandEnergyOnMomentum]

/-- The occupied upper-band radial region on the nonnegative axis ends at the
metallic Fermi radius, including the empty occupied interval at the band edge. -/
theorem upperBand_radialOccupiedRegion_inter_nonneg
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    occupiedRegion (radialBandEnergy v m) fermiEnergy .upper ∩ Set.Ici 0 =
      Set.Iio (metallicFermiRadius v m fermiEnergy) ∩ Set.Ici 0 := by
  apply occupiedRegion_inter_eq_Iio_inter_of_strictMonoOn
  · simpa only [radialBandEnergy, bandEnergy_upper] using strictMonoOn_energy_radial v m hv
  · exact metallicFermiRadius_nonneg v m fermiEnergy
  · simpa only [radialBandEnergy, bandEnergy_upper] using
      energy_metallicFermiRadius v m fermiEnergy hv hmF

/-- The upper-band Fermi surface restricted to nonnegative radial momenta
is the singleton containing the explicit Fermi radius. -/
theorem upperBand_radialFermiSurface_inter_nonneg
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    fermiSurface (radialBandEnergy v m) fermiEnergy .upper ∩ Set.Ici 0 =
      {metallicFermiRadius v m fermiEnergy} := by
  apply fermiSurface_inter_eq_singleton_of_injOn
  · simpa only [radialBandEnergy, bandEnergy_upper] using
      (strictMonoOn_energy_radial v m hv).injOn
  · exact metallicFermiRadius_nonneg v m fermiEnergy
  · simpa only [radialBandEnergy, bandEnergy_upper] using
      energy_metallicFermiRadius v m fermiEnergy hv hmF

end

end QuantumTheory.Models.MassiveDirac
