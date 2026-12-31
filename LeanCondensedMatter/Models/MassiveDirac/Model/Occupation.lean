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

/-- The occupied upper-band radial region on the nonnegative axis ends at the
metallic Fermi radius, including the empty occupied interval at the band edge. -/
theorem upperBand_radialOccupiedRegion_inter_nonneg
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    occupiedRegion (radialBandEnergy v m) fermiEnergy .upper ∩ Set.Ici 0 =
      Set.Iio (metallicFermiRadius v m fermiEnergy hv hmF) ∩ Set.Ici 0 := by
  apply occupiedRegion_inter_eq_Iio_inter_of_strictMonoOn
  · intro p hp q hq hpq
    change bandEnergy .upper v m p 0 < bandEnergy .upper v m q 0
    simpa only [bandEnergy_upper] using (strictMonoOn_energy_radial v m hv) hp hq hpq
  · exact metallicFermiRadius_nonneg v m fermiEnergy hv hmF
  · simpa only [radialBandEnergy, bandEnergy_upper] using
      energy_metallicFermiRadius v m fermiEnergy hv hmF

/-- The upper-band Fermi surface restricted to nonnegative radial momenta
is the singleton containing the explicit Fermi radius. -/
theorem upperBand_radialFermiSurface_inter_nonneg
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    fermiSurface (radialBandEnergy v m) fermiEnergy .upper ∩ Set.Ici 0 =
      {metallicFermiRadius v m fermiEnergy hv hmF} := by
  apply fermiSurface_inter_eq_singleton_of_injOn
  · intro p hp q hq heq
    apply (strictMonoOn_energy_radial v m hv).injOn hp hq
    change bandEnergy .upper v m p 0 = bandEnergy .upper v m q 0 at heq
    simpa only [bandEnergy_upper] using heq
  · exact metallicFermiRadius_nonneg v m fermiEnergy hv hmF
  · simpa only [radialBandEnergy, bandEnergy_upper] using
      energy_metallicFermiRadius v m fermiEnergy hv hmF

end

end QuantumTheory.Models.MassiveDirac
