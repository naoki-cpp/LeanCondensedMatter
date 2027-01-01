import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.RelaxationTime
import LeanCondensedMatter.Models.MassiveDirac.Disorder.TransportRate
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import LeanCondensedMatter.Transport.Analysis.FermiCircle
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Drude conductivity of the massive Dirac model

The stationary first harmonic of the on-shell Born collision equation gives the
transport lifetime, not the single-particle lifetime. In the metallic regime,
the zero-temperature relaxation-time formula then gives

```text
σxx = e² ℏ v² (εF² - m²) / [π W (εF² + 3 m²)].
```

[Ado et al., §III.B, Eqs. (20), (22)](https://arxiv.org/pdf/1710.09354#page=5)
call this leading weak-disorder result the Drude approximation. For white noise
in Eqs. (2)–(3), take ℏ = v = 1, W = 2π α₀ and α₁ = α₂ = 0. The paper uses
εF > m > 0; the shell identity here holds for εF > |m|, v ≠ 0, ℏ > 0 and W > 0.
For nonzero charge it is W σxx, not σxx, that has a finite limit as W → 0⁺.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- The Born collision on the upper-band Fermi circle admits the driven
stationary first-harmonic solution, and its current is the existing Born-RTA
conductivity times the electric field. The shell reduction and linearized
driving equation are the kinetic model; no exact Kubo limit is claimed. -/
theorem stationaryBornFermiCircle_current_eq
    (e field hbar v m fermiEnergy disorderStrength : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    let τ := continuumBornUpperBandPositiveTransportLifetime
      v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF
    let speed := radialEnergyDerivative v m (metallicFermiRadius v m fermiEnergy hvelocity hmF.le)
    let response : ℝ → ℝ := fun θ => (e * field * speed * τ.lifetime) * Real.cos θ
    (∀ φ, continuumBornUpperBandFermiCircleRatePrefactor
        v fermiEnergy disorderStrength hbar hvelocity hhbar.ne' *
        circleCollision (diracFactor m fermiEnergy ((abs_nonneg m).trans_lt hmF).ne')
          response φ = -(e * field * speed * Real.cos φ)) ∧
      e * upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy hvelocity hmF *
        (⨍ θ in (0 : ℝ)..(2 * Real.pi), (speed * Real.cos θ) * response θ) =
      field * zeroTemperatureRelaxationTimeLongitudinalConductivity
        e hbar v m fermiEnergy hvelocity hmF τ := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  intro τ speed response
  have _hF := ((abs_nonneg m).trans_lt hmF).ne'
  constructor
  · intro φ
    refine circleCollision_stationary_electricField _
      (by unfold diracFactor; fun_prop)
      (fun θ => by simp only [diracFactor, Real.cos_two_pi_sub])
      _ e field speed τ ?_ φ
    exact mul_inv_cancel₀ (continuumBornUpperBandTransportScatteringRate_pos
      v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF).ne'
  · change e * upperBandFermiSurfaceDensityOfStates hbar v m fermiEnergy hvelocity hmF *
        (⨍ θ in (0 : ℝ)..(2 * Real.pi), (speed * Real.cos θ) *
          ((e * field * speed * τ.lifetime) * Real.cos θ)) = _
    rw [circle_electricField_current_eq]
    unfold zeroTemperatureRelaxationTimeLongitudinalConductivity
    rw [isotropicFermiSurfaceMeanSquareVelocityX, AngularHarmonics.intervalAverage_mul_cos_sq]

/-- Drude benchmark away from zero disorder and a vanishing angular denominator. -/
def bornRtaLongitudinalConductivityClosedForm
    (e hbar v m fermiEnergy disorderStrength : ℝ)
    (_hden : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0) (_hdisorder : disorderStrength ≠ 0) : ℝ :=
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
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    zeroTemperatureRelaxationTimeLongitudinalConductivity
        e hbar v m fermiEnergy hvelocity hmF
        (continuumBornUpperBandPositiveTransportLifetime
          v m fermiEnergy disorderStrength hbar
          hvelocity hhbar hdisorder hmF) =
      bornRtaLongitudinalConductivityClosedForm e hbar v m fermiEnergy disorderStrength
        (by have := (abs_nonneg m).trans_lt hmF; positivity) hdisorder.ne' := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  have hF : 0 < fermiEnergy := (abs_nonneg m).trans_lt hmF
  rw [zeroTemperatureRelaxationTimeLongitudinalConductivity_eq _ _ _ _ _ _ hvelocity hmF]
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
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    disorderStrength *
        zeroTemperatureRelaxationTimeLongitudinalConductivity
          e hbar v m fermiEnergy hvelocity hmF
          (continuumBornUpperBandPositiveTransportLifetime
            v m fermiEnergy disorderStrength hbar
            hvelocity hhbar hdisorder hmF) =
      e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
        (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  rw [zeroTemperatureRelaxationTimeLongitudinalConductivity_bornTransportLifetime_eq
    e hbar v m fermiEnergy disorderStrength hvelocity hhbar hdisorder hmF]
  exact mul_div_cancel₀ _ hdisorder.ne'

/-- Positive disorder tends to zero from above. The scaled benchmark has a finite
limit even though the unscaled formula has no value at zero. -/
theorem tendsto_disorderStrength_mul_bornRtaLongitudinalConductivityClosedForm
    (e hbar v m fermiEnergy : ℝ) (hden : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0) :
    Tendsto
      (fun w : Set.Ioi (0 : ℝ) =>
        w.1 * bornRtaLongitudinalConductivityClosedForm
          e hbar v m fermiEnergy w.1 hden (show 0 < w.1 from w.2).ne')
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        (e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
          (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)))) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun w => ?_)
  have hw := (show 0 < w.1 from w.2).ne'
  exact (mul_div_cancel₀ _ hw).symm

end

end QuantumTheory.Models.MassiveDirac
