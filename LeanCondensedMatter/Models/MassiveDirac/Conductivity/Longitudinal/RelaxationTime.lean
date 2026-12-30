import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Transport.Analysis.RadialDensityOfStates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Zero-temperature relaxation-time longitudinal conductivity benchmark

This file introduces the first finite longitudinal electrical-conductivity benchmark for the
metallic two-dimensional massive Dirac model.  The Fermi-surface kinematics are exact consequences
of the clean spectrum, while the positive transport lifetime `τ_tr` is an explicit phenomenological
input of the relaxation-time approximation.  This benchmark supplies one scalar `τ_tr` outside the
Fermi-surface angular average, so it assumes that the transport lifetime is uniform around the
isotropic Fermi circle.  An angle-dependent lifetime would instead require the Fermi-surface average
of `v_x² τ_tr(θ)`.

The Fermi-level state-count factor is not inserted as a closed formula.  It is defined from the
isotropic Fermi-circle Jacobian in the physical-momentum convention,

```text
D_F = [1 / (2πℏ)^2] * [2π p_F / |dE/dp|_F],
```

and is then reduced to the standard massive-Dirac expression.  At zero temperature, where the
longitudinal intraband weight is supported on the Fermi surface, the finite benchmark is

```text
σxx^RTA = e^2 D_F <v_x^2>_FS τ_tr.
```

The Fermi velocity and closed benchmark reduce to Ado et al., arXiv:1710.09354, Eqs. (17)
and (22) in their units `ℏ = v = 1`, with `τ_tr` supplied rather than derived from disorder.
No self-energy, single-particle lifetime, vertex correction, or exact clean DC conductivity is
identified with `τ_tr` in this module.  A finite-temperature extension must replace the sharp
Fermi-surface factor by the appropriate energy integral weighted by the occupation derivative.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

/-- Upper-band Fermi-surface density-of-states factor from the isotropic radial Jacobian in the
physical-momentum measure `d²p/(2πℏ)²`.

The strict metallic regime ensures both a positive Fermi radius and a nonzero radial slope. -/
def upperBandFermiSurfaceDensityOfStates
    (hbar v m fermiEnergy : ℝ) [NeZero hbar] (hv : v ≠ 0) (hmF : |m| < fermiEnergy) : ℝ :=
  radialDensityOfStates 2 (Real.pi * momentumMeasurePrefactor hbar) (metallicFermiRadius v m fermiEnergy hv hmF.le)
    (radialEnergyDerivative v m (metallicFermiRadius v m fermiEnergy hv hmF.le)) (by norm_num)
    (radialEnergyDerivative_pos m hv (metallicFermiRadius_pos v m fermiEnergy hv hmF)).ne'

/-- In the strict metallic regime `|m| < ε_F`, the Fermi-circle Jacobian gives the single-cone
upper-band DOS

`D_F = ε_F / (2π ℏ² v²)`.
-/
theorem upperBandFermiSurfaceDensityOfStates_eq
    (hbar v m fermiEnergy : ℝ) [NeZero hbar] (hhbar : hbar ≠ 0) (hv : v ≠ 0)
    (hmF : |m| < fermiEnergy) :
    upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy hv hmF =
      fermiEnergy / (2 * Real.pi * hbar ^ 2 * v ^ 2) := by
  have hF := (abs_nonneg m).trans_lt hmF
  have hp := metallicFermiRadius_pos v m fermiEnergy hv hmF
  have _hE : energy v m (metallicFermiRadius v m fermiEnergy hv hmF.le) 0 ≠ 0 := by
    rw [energy_metallicFermiRadius v m fermiEnergy hv hmF.le]
    exact hF.ne'
  have _hnum := mul_ne_zero (pow_ne_zero 2 hv) hp.ne'
  have _hslope := (radialEnergyDerivative_pos m hv hp).ne'
  rw [upperBandFermiSurfaceDensityOfStates, radialDensityOfStates,
    abs_of_pos (radialEnergyDerivative_pos m hv hp), radialEnergyDerivative_eq _hE,
    energy_metallicFermiRadius v m fermiEnergy hv hmF.le]
  unfold momentumMeasurePrefactor
  norm_num
  field_simp [hhbar, hv, hp.ne', hF.ne', Real.pi_ne_zero]

/-- Zero-temperature Fermi-surface relaxation-time-approximation benchmark for the longitudinal
electrical conductivity.

The supplied `transportLifetime` is `τ_tr`, a positive current-relaxation time assumed uniform around
the isotropic Fermi circle, which is why it multiplies the angularly averaged `v_x²` as one scalar.
This definition does not claim that `τ_tr` follows from the clean Hamiltonian or from a self-energy
broadening. -/
def zeroTemperatureRelaxationTimeLongitudinalConductivity
    (e hbar v m fermiEnergy : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hmF : |m| < fermiEnergy) (transportLifetime : PositiveTransportLifetime) : ℝ :=
  fermiSurfaceRelaxationTimeConductivity e
    (upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy hv hmF)
    (isotropicFermiSurfaceMeanSquareVelocityX v m fermiEnergy hv hmF.le) transportLifetime

/-- Closed single-cone zero-temperature massive-Dirac relaxation-time benchmark

`σxx^RTA = e² τ_tr (ε_F² - m²) / (4π ℏ² ε_F)`.
-/
theorem zeroTemperatureRelaxationTimeLongitudinalConductivity_eq
    (e hbar v m fermiEnergy : ℝ) [NeZero hbar]
    (transportLifetime : PositiveTransportLifetime)
    (hhbar : hbar ≠ 0) (hv : v ≠ 0)
    (hmF : |m| < fermiEnergy) :
    zeroTemperatureRelaxationTimeLongitudinalConductivity
        e hbar v m fermiEnergy hv hmF transportLifetime =
      e ^ 2 * transportLifetime.lifetime * (fermiEnergy ^ 2 - m ^ 2) /
        (4 * Real.pi * hbar ^ 2 * fermiEnergy) := by
  have hfermiNe := ((abs_nonneg m).trans_lt hmF).ne'
  unfold zeroTemperatureRelaxationTimeLongitudinalConductivity fermiSurfaceRelaxationTimeConductivity
  rw [upperBandFermiSurfaceDensityOfStates_eq hbar v m fermiEnergy hhbar hv hmF,
    isotropicFermiSurfaceMeanSquareVelocityX_eq v m fermiEnergy hv hmF.le hfermiNe]
  field_simp [hhbar, hv, hfermiNe, Real.pi_ne_zero]
  ring

/-- With nonzero charge and nonzero `ℏ`, the finite zero-temperature RTA longitudinal conductivity
is positive in the strict metallic regime. -/
theorem zeroTemperatureRelaxationTimeLongitudinalConductivity_pos
    (e hbar v m fermiEnergy : ℝ) [NeZero hbar]
    (transportLifetime : PositiveTransportLifetime)
    (he : e ≠ 0) (hhbar : hbar ≠ 0) (hv : v ≠ 0)
    (hmF : |m| < fermiEnergy) :
    0 < zeroTemperatureRelaxationTimeLongitudinalConductivity
      e hbar v m fermiEnergy hv hmF transportLifetime := by
  apply fermiSurfaceRelaxationTimeConductivity_pos
  · exact he
  · exact radialDensityOfStates_pos 2 _ _ _ (by norm_num)
      (mul_pos Real.pi_pos (momentumMeasurePrefactor_pos hbar hhbar))
      (metallicFermiRadius_pos v m fermiEnergy hv hmF)
      (radialEnergyDerivative_pos m hv (metallicFermiRadius_pos v m fermiEnergy hv hmF)).ne'
  · exact isotropicFermiSurfaceMeanSquareVelocityX_pos v m fermiEnergy hv hmF

end

end QuantumTheory.Models.MassiveDirac
