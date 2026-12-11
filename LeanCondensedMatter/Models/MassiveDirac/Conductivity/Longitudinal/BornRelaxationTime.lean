import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.RelaxationTime
import LeanCondensedMatter.Models.MassiveDirac.Disorder.TransportRate
import LeanCondensedMatter.Transport.Analysis.FermiSurface
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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
    have hW : Continuous (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy) := by
      unfold upperBandFermiSurfaceScalarOverlapWeight
      fun_prop
    have hsym : ∀ θ, upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy
        (2 * Real.pi - θ) = upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy θ := by
      intro θ
      simp only [upperBandFermiSurfaceScalarOverlapWeight, Real.cos_two_pi_sub]
    apply circleCollision_stationary_electricField _ hW hsym _ e field speed τ
    change continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar *
      (continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar)⁻¹ = 1
    exact mul_inv_cancel₀
      (continuumBornUpperBandTransportScatteringRate_pos
        v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF).ne'
  · change e * upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy *
        AngularHarmonics.circleMean (fun θ => (speed * Real.cos θ) *
          ((e * field * speed * τ.lifetime) * Real.cos θ)) = _
    rw [circle_electricField_current_eq]
    unfold zeroTemperatureRelaxationTimeLongitudinalConductivity
    rw [isotropicFermiSurfaceMeanSquareVelocityX, isotropicMeanSquareRadialGroupVelocityX_eq]

private theorem continuumBornUpperBandTransportLifetime_eq_closed
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) (hdisorder : disorderStrength ≠ 0)
    (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportLifetime
        v m fermiEnergy disorderStrength hbar =
      4 * hbar ^ 3 * v ^ 2 * fermiEnergy /
        (disorderStrength * (fermiEnergy ^ 2 + 3 * m ^ 2)) := by
  have hfermiSq : 0 < fermiEnergy ^ 2 := sq_pos_of_ne_zero hfermiEnergy
  have hsum : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt
      (add_pos_of_pos_of_nonneg hfermiSq
        (mul_nonneg (by norm_num) (sq_nonneg m)))
  unfold continuumBornUpperBandTransportLifetime
  rw [continuumBornUpperBandTransportScatteringRate_eq
    v m fermiEnergy disorderStrength hbar hvelocity hhbar hfermiEnergy]
  field_simp [hvelocity, hhbar, hdisorder, hfermiEnergy, hsum]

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
      e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
        (Real.pi * disorderStrength * (fermiEnergy ^ 2 + 3 * m ^ 2)) := by
  have hfermiPos : 0 < fermiEnergy := lt_of_le_of_lt (abs_nonneg m) hmF
  have hfermiNe : fermiEnergy ≠ 0 := ne_of_gt hfermiPos
  have hhbarNe : hbar ≠ 0 := ne_of_gt hhbar
  have hdisorderNe : disorderStrength ≠ 0 := ne_of_gt hdisorder
  have hfermiSq : 0 < fermiEnergy ^ 2 := sq_pos_of_ne_zero hfermiNe
  have hsum : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt
      (add_pos_of_pos_of_nonneg hfermiSq
        (mul_nonneg (by norm_num) (sq_nonneg m)))
  rw [zeroTemperatureRelaxationTimeLongitudinalConductivity_eq
    e hbar v m fermiEnergy
    (continuumBornUpperBandPositiveTransportLifetime
      v m fermiEnergy disorderStrength hbar
      hvelocity hhbar hdisorder hmF)
    hhbarNe hvelocity hmF]
  simp only [continuumBornUpperBandPositiveTransportLifetime]
  rw [continuumBornUpperBandTransportLifetime_eq_closed
    v m fermiEnergy disorderStrength hbar
    hvelocity hhbarNe hdisorderNe hfermiNe]
  field_simp [hhbarNe, hvelocity, hdisorderNe, hfermiNe, hsum, Real.pi_ne_zero]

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
  have hdisorderNe : disorderStrength ≠ 0 := ne_of_gt hdisorder
  have hfermiPos : 0 < fermiEnergy := lt_of_le_of_lt (abs_nonneg m) hmF
  have hfermiNe : fermiEnergy ≠ 0 := ne_of_gt hfermiPos
  have hfermiSq : 0 < fermiEnergy ^ 2 := sq_pos_of_ne_zero hfermiNe
  have hsum : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt
      (add_pos_of_pos_of_nonneg hfermiSq
        (mul_nonneg (by norm_num) (sq_nonneg m)))
  field_simp [hdisorderNe, hsum, Real.pi_ne_zero]

end

end QuantumTheory.Models.MassiveDirac
