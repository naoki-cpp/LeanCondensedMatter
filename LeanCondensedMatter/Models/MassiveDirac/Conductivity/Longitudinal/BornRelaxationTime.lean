import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.RelaxationTime
import LeanCondensedMatter.Models.MassiveDirac.Disorder.TransportRate
import LeanCondensedMatter.Transport.Analysis.FermiSurface
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Microscopic Born specialization of the longitudinal RTA benchmark

This module is the conductivity-level bridge from the microscopic scalar-disorder Born transport
lifetime to the already-owned zero-temperature relaxation-time benchmark.  It introduces no second
conductivity definition: the existing `zeroTemperatureRelaxationTimeLongitudinalConductivity` is
evaluated directly on `continuumBornUpperBandPositiveTransportLifetime`.

For fixed positive disorder strength `W`, the resulting benchmark is

```text
σxx^(Born-RTA) = e² ℏ v² (εF² - m²) / [π W (εF² + 3 m²)].
```

This is the white-noise specialization of Ado et al., arXiv:1710.09354, Eqs. (2), (20), (22):
in their units ℏ = v = 1, set W = 2π α₀ and α₁ = α₂ = 0. The equality here is exact for
the shell model; the paper gives the leading longitudinal term for weak disorder.

Thus the raw weak-disorder conductivity has the expected `1/W` Drude scaling.  The finite quantity
for comparison with a later controlled Středa weak-disorder theorem is `W * σxx`, not a finite
`W → 0⁺` limit of `σxx` itself.

No Kubo/Středa broadening limit, exact disorder average, SCBA/Ward statement, crossed diagram, or
ultraviolet/thermodynamic limit is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

/-- The Born collision on the upper-band Fermi circle admits the driven
stationary first-harmonic solution, and its current is the existing Born-RTA
conductivity times the electric field. The shell reduction and linearized
driving equation are the kinetic model; no exact Kubo limit is claimed. -/
theorem stationaryBornFermiCircle_current_eq
    (e field hbar v m fermiEnergy disorderStrength : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    let τ := continuumBornUpperBandPositiveTransportLifetime
      v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF
    let speed := radialEnergyDerivative v m (metallicFermiRadius v m fermiEnergy)
    let response : ℝ → ℝ := fun θ => (e * field * speed * τ.lifetime) * Real.cos θ
    (∀ φ, continuumBornUpperBandFermiCircleRatePrefactor
        v fermiEnergy disorderStrength hbar *
        circleCollision (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy)
          response φ = -(e * field * speed * Real.cos φ)) ∧
      e * upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy *
        AngularHarmonics.circleMean (fun θ => (speed * Real.cos θ) * response θ) =
      field * zeroTemperatureRelaxationTimeLongitudinalConductivity
        e hbar v m fermiEnergy τ := by
  intro τ speed response
  constructor
  · intro φ
    have h := continuumBornUpperBandCollision_firstHarmonic
      v m fermiEnergy disorderStrength hbar (e * field * speed * τ.lifetime) 0 φ
    simp only [zero_mul, add_zero] at h
    have hτ : continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar *
        τ.lifetime = 1 :=
      mul_inv_cancel₀ (continuumBornUpperBandTransportScatteringRate_pos
        v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF).ne'
    dsimp only [response]
    rw [h, neg_mul, mul_assoc, mul_left_comm _ (e * field * speed), ← mul_assoc _ τ.lifetime,
      hτ, one_mul]
  · change e * upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy *
        AngularHarmonics.circleMean (fun θ => (speed * Real.cos θ) *
          ((e * field * speed * τ.lifetime) * Real.cos θ)) = _
    rw [circle_electricField_current_eq]
    unfold zeroTemperatureRelaxationTimeLongitudinalConductivity
    rw [isotropicFermiSurfaceMeanSquareVelocityX, isotropicMeanSquareRadialGroupVelocityX_eq]

/-- Totalized Drude benchmark. Only positive disorder has a transport interpretation;
the value at zero is not the clean limit. -/
def bornRtaLongitudinalConductivityClosedForm
    (e hbar v m fermiEnergy disorderStrength : ℝ) : ℝ :=
  e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
    (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)) / disorderStrength

/-- The zero-temperature massive-Dirac RTA benchmark evaluated on the microscopic Born transport
lifetime has the explicit `1/W` form

`σxx = e² ℏ v² (εF² - m²) / [π W (εF² + 3 m²)]`.

The positivity assumptions are exactly those used to package the microscopic lifetime as a
`PositiveTransportLifetime`; no finite clean-disorder limit is asserted. -/
theorem zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    (e hbar v m fermiEnergy disorderStrength : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    zeroTemperatureRelaxationTimeLongitudinalConductivity
        e hbar v m fermiEnergy
        (continuumBornUpperBandPositiveTransportLifetime
          v m fermiEnergy disorderStrength hbar
          hvelocity hhbar hdisorder hmF) =
      bornRtaLongitudinalConductivityClosedForm e hbar v m fermiEnergy disorderStrength := by
  have hF : 0 < fermiEnergy := (abs_nonneg m).trans_lt hmF
  rw [zeroTemperatureRelaxationTimeLongitudinalConductivity_eq _ _ _ _ _ _ hhbar.ne' hvelocity hmF]
  simp only [continuumBornUpperBandPositiveTransportLifetime, continuumBornUpperBandTransportLifetime,
    continuumBornUpperBandTransportScatteringRate_eq v m fermiEnergy disorderStrength hbar
      hvelocity hhbar.ne' hF.ne', bornRtaLongitudinalConductivityClosedForm]
  rw [show fermiEnergy + 3 * m ^ 2 / fermiEnergy =
    (fermiEnergy ^ 2 + 3 * m ^ 2) / fermiEnergy by field_simp]
  rw [div_mul_div_comm, inv_div]
  field_simp

/-- Multiplying the microscopic Born-RTA longitudinal conductivity by the disorder strength removes
the Drude `1/W` scaling and exposes the finite coefficient that a controlled weak-disorder Středa
calculation should reproduce. -/
theorem disorderStrength_mul_zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    (e hbar v m fermiEnergy disorderStrength : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    disorderStrength *
        zeroTemperatureRelaxationTimeLongitudinalConductivity
          e hbar v m fermiEnergy
          (continuumBornUpperBandPositiveTransportLifetime
            v m fermiEnergy disorderStrength hbar
            hvelocity hhbar hdisorder hmF) =
      e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
        (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)) := by
  rw [zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    e hbar v m fermiEnergy disorderStrength hvelocity hhbar hdisorder hmF]
  exact mul_div_cancel₀ _ hdisorder.ne'

end

end QuantumTheory.Models.MassiveDirac
