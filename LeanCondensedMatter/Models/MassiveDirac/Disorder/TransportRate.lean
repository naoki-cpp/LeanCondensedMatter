import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Transport.Core.ScatteringRate
import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Models.MassiveDirac.Disorder.SingleParticleRate
import LeanCondensedMatter.Transport.Analysis.FermiCircle
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Metallic upper-band Born transport scattering

The single-particle scattering rate and lifetime follow from Born damping in
`Disorder.SingleParticleRate`. This module owns the upper-band transport scattering rate and
lifetime for short-range scalar disorder, using the same Fermi-circle normalization and
the additional current-relaxing factor `1 - cos θ`.

For `|m| < ε_F`, the gauge-independent upper-band projector overlap reduces to

```text
W(θ) = [1 + m²/ε_F² + (1 - m²/ε_F²) cos θ] / 2,
```

so the unweighted and transport-weighted angular means
give the relation between `τ_sp` and `τ_tr` (Ado et al., arXiv:1710.09354,
Eqs. (18)–(20), white-noise disorder). Normalize the angular weights before
multiplying by the common rate prefactor. This avoids dividing by a vanishing
scattering rate. Finite lifetimes below require a nonzero rate.
No Kubo ladder equation, Ward identity, crossed diagram, or identification with the exact disorder-
averaged conductivity is claimed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

/-- Upper-band overlap factor in the single-particle Born rate. -/
def isotropicUpperBandSingleParticleAngularWeight
    (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) : ℝ :=
  (⨍ θ in (0 : ℝ)..(2 * Real.pi), diracFactor m fermiEnergy hfermiEnergy θ)

/-- The unweighted scalar-disorder overlap average is `(1 + m²/ε_F²)/2`. -/
theorem isotropicUpperBandSingleParticleAngularWeight_eq
    (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    isotropicUpperBandSingleParticleAngularWeight m fermiEnergy hfermiEnergy =
      (1 + m ^ 2 / fermiEnergy ^ 2) / 2 := by
  unfold isotropicUpperBandSingleParticleAngularWeight
  exact AngularHarmonics.intervalAverage_affineCosine _ _

/-- The dimensionless loss weight stays positive even when the common rate vanishes. -/
theorem isotropicUpperBandSingleParticleAngularWeight_pos (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    0 < isotropicUpperBandSingleParticleAngularWeight m fermiEnergy hfermiEnergy := by
  rw [isotropicUpperBandSingleParticleAngularWeight_eq]
  positivity

/-- Upper-band transport mean, weighted by `1 - cos θ`. -/
def isotropicUpperBandTransportAngularWeight
    (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) : ℝ :=
  circleHarmonicRate (diracFactor m fermiEnergy hfermiEnergy) 1

/-- The scalar-disorder transport angular weight is `(1 + 3 m²/ε_F²)/4`. -/
theorem isotropicUpperBandTransportAngularWeight_eq
    (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    isotropicUpperBandTransportAngularWeight m fermiEnergy hfermiEnergy =
      (1 + 3 * (m ^ 2 / fermiEnergy ^ 2)) / 4 := by
  simp only [isotropicUpperBandTransportAngularWeight, circleHarmonicRate, Int.cast_one,
    one_mul, diracFactor]
  have hc := AngularHarmonics.intervalAverage_mul_affineCosine
    ((1 + m ^ 2 / fermiEnergy ^ 2) / 2) ((1 - m ^ 2 / fermiEnergy ^ 2) / 2) 1 (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hc
  rw [hc]
  ring

/-- Common continuum Born Fermi-circle rate prefactor after isolating the dimensionless projector
angular weight. Its normalization is checked below against the already-derived self-energy rate. -/
def continuumBornUpperBandFermiCircleRatePrefactor
    (v fermiEnergy disorderStrength hbar : ℝ) (_hv : v ≠ 0) (_hhbar : hbar ≠ 0) : ℝ :=
  disorderStrength * fermiEnergy / (hbar ^ 3 * v ^ 2)

/-- The microscopic single-particle rate factorizes into the common Fermi-circle prefactor and the
unweighted projector-overlap average. -/
theorem continuumBornUpperBandSingleParticleScatteringRate_eq_prefactor_mul_angularWeight
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandSingleParticleScatteringRate
        v m fermiEnergy disorderStrength hbar hhbar hfermiEnergy =
      continuumBornUpperBandFermiCircleRatePrefactor
          v fermiEnergy disorderStrength hbar hv hhbar *
        isotropicUpperBandSingleParticleAngularWeight m fermiEnergy hfermiEnergy := by
  rw [continuumBornUpperBandSingleParticleScatteringRate_eq v m fermiEnergy disorderStrength hbar
    hv hhbar hfermiEnergy,
    isotropicUpperBandSingleParticleAngularWeight_eq]
  unfold continuumBornUpperBandFermiCircleRatePrefactor
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [hfermiEnergy]

/-- Upper-band Born transport scattering rate obtained from the same microscopic scalar-disorder
normalization as `1/τ_sp`, but with the current-relaxing `1 - cos θ` angular weight. -/
def continuumBornUpperBandTransportScatteringRate
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hfermiEnergy : fermiEnergy ≠ 0) : ℝ :=
  continuumBornUpperBandFermiCircleRatePrefactor
      v fermiEnergy disorderStrength hbar hv hhbar *
    isotropicUpperBandTransportAngularWeight m fermiEnergy hfermiEnergy

/-- Closed physical-momentum expression for the upper-band Born transport scattering rate. -/
theorem continuumBornUpperBandTransportScatteringRate_eq
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportScatteringRate
        v m fermiEnergy disorderStrength hbar hv hhbar hfermiEnergy =
      disorderStrength / (4 * hbar ^ 3 * v ^ 2) *
        (fermiEnergy + 3 * m ^ 2 / fermiEnergy) := by
  rw [continuumBornUpperBandTransportScatteringRate,
    isotropicUpperBandTransportAngularWeight_eq m fermiEnergy hfermiEnergy]
  unfold continuumBornUpperBandFermiCircleRatePrefactor
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [hfermiEnergy]

/-- The Born transport scattering rate is positive for positive disorder strength and positive
`ℏ` in the strict metallic regime `|m| < εF`. -/
theorem continuumBornUpperBandTransportScatteringRate_pos
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar hvelocity hhbar.ne' ((abs_nonneg m).trans_lt hmF).ne' := by
  have hfermiPos : 0 < fermiEnergy := lt_of_le_of_lt (abs_nonneg m) hmF
  rw [continuumBornUpperBandTransportScatteringRate_eq
    v m fermiEnergy disorderStrength hbar hvelocity hhbar.ne' hfermiPos.ne']
  positivity

/-- The ratio of the two dimensionless collision weights, independent of the common
rate prefactor. Its reciprocal dresses the projected current in the metallic regime. -/
theorem isotropicUpperBandTransportAngularWeight_div_singleParticleAngularWeight
    (m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    isotropicUpperBandTransportAngularWeight m fermiEnergy hfermiEnergy /
      isotropicUpperBandSingleParticleAngularWeight m fermiEnergy hfermiEnergy =
      (fermiEnergy ^ 2 + 3 * m ^ 2) / (2 * (fermiEnergy ^ 2 + m ^ 2)) := by
  have _hpos := isotropicUpperBandSingleParticleAngularWeight_pos m fermiEnergy hfermiEnergy
  rw [isotropicUpperBandTransportAngularWeight_eq, isotropicUpperBandSingleParticleAngularWeight_eq]
  field_simp
  ring

/-- The rate comparison in multiplicative form, without dividing by a scattering rate. -/
theorem continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar hv hhbar hfermiEnergy =
      (fermiEnergy ^ 2 + 3 * m ^ 2) / (2 * (fermiEnergy ^ 2 + m ^ 2)) *
        continuumBornUpperBandSingleParticleScatteringRate v m fermiEnergy disorderStrength hbar hhbar hfermiEnergy := by
  rw [continuumBornUpperBandSingleParticleScatteringRate_eq_prefactor_mul_angularWeight
        _ _ _ _ _ hv hhbar hfermiEnergy,
    ← isotropicUpperBandTransportAngularWeight_div_singleParticleAngularWeight m fermiEnergy hfermiEnergy,
    continuumBornUpperBandTransportScatteringRate, mul_left_comm,
    div_mul_cancel₀ _ (isotropicUpperBandSingleParticleAngularWeight_pos m fermiEnergy hfermiEnergy).ne']

/-- A nonzero transport rate rules out zero single-particle damping by the rate comparison. -/
theorem continuumBornUpperBandDampingEnergy_ne_zero_of_transportRate_ne_zero
    {v m fermiEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    {hv : v ≠ 0} {hhbar : hbar ≠ 0} {hF : fermiEnergy ≠ 0}
    (hrate : continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar hv hhbar hF ≠ 0) :
    continuumBornUpperBandDampingEnergy v m fermiEnergy disorderStrength hbar hF ≠ 0 := by
  rw [continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate] at hrate
  intro hΓ
  apply hrate
  unfold continuumBornUpperBandSingleParticleScatteringRate scatteringRateOfDamping
  rw [hΓ, mul_zero, zero_div, mul_zero]

/-- Upper-band Born transport lifetime on the nonzero-rate domain. -/
def continuumBornUpperBandTransportLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hF : fermiEnergy ≠ 0)
    (_hrate : continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar hv hhbar hF ≠ 0) : ℝ :=
  (continuumBornUpperBandTransportScatteringRate
    v m fermiEnergy disorderStrength hbar hv hhbar hF)⁻¹

/-- The microscopic Born transport lifetime is positive in the physical metallic regime. -/
theorem continuumBornUpperBandTransportLifetime_pos
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandTransportLifetime v m fermiEnergy disorderStrength hbar
      hvelocity hhbar.ne' ((abs_nonneg m).trans_lt hmF).ne'
      (continuumBornUpperBandTransportScatteringRate_pos
        v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF).ne' :=
  inv_pos.mpr (continuumBornUpperBandTransportScatteringRate_pos
    v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF)

/-- Transport lifetime as a vertex factor times the single-particle lifetime. -/
theorem continuumBornUpperBandTransportLifetime_eq_factor_mul_singleParticleLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hF : fermiEnergy ≠ 0)
    (hrate : continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar hv hhbar hF ≠ 0) :
    continuumBornUpperBandTransportLifetime v m fermiEnergy disorderStrength hbar hv hhbar hF hrate =
      (2 * (fermiEnergy ^ 2 + m ^ 2) / (fermiEnergy ^ 2 + 3 * m ^ 2)) *
        lifetimeOfDamping hbar (continuumBornUpperBandDampingEnergy
          v m fermiEnergy disorderStrength hbar hF) hhbar
            (continuumBornUpperBandDampingEnergy_ne_zero_of_transportRate_ne_zero hrate) := by
  have hprod := hrate
  rw [continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate] at hprod
  have _hfactor := left_ne_zero_of_mul hprod
  have _hsingle := right_ne_zero_of_mul hprod
  unfold continuumBornUpperBandTransportLifetime
  rw [continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate _ _ _ _ _ hv hhbar hF,
    mul_inv, inv_div]
  rfl

/-- Package the microscopic Born transport lifetime as the generic positive current-relaxation datum
consumed by the longitudinal RTA benchmark. This bridge does not identify the derivation with a
Kubo ladder resummation; it only records the positive scalar lifetime obtained from the Born angular
transport kernel above. -/
def continuumBornUpperBandPositiveTransportLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) : PositiveTransportLifetime where
  lifetime := continuumBornUpperBandTransportLifetime v m fermiEnergy disorderStrength hbar
    hvelocity hhbar.ne' ((abs_nonneg m).trans_lt hmF).ne'
    (continuumBornUpperBandTransportScatteringRate_pos
      v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF).ne'
  lifetime_pos := continuumBornUpperBandTransportLifetime_pos
    v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF

end

end QuantumTheory.Models.MassiveDirac
