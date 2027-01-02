import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false

/-!
# Occupation-weighted Berry weight for the massive Dirac cone

For a single continuum Dirac cone, the occupied-state response keeps the ultraviolet regulator
explicit. After angular reduction and the change from radial momentum to the positive Dirac energy
`ε`, the dimensionless Berry-weight density of band sign `s = ±1` is

```text
-s m / (2 ε²).
```

The canonical zero-temperature finite-cutoff response multiplies that density by the generic strict
Fermi occupation evaluated on the actual signed band energy `s ε` and integrates both bands over the
common positive-energy interval `[|m|, Λ]`. Under `|m| ≤ εF ≤ Λ`, occupation leaves the lower band
filled away from the massless endpoint and truncates the upper-band integral at `εF`, giving

```text
m / (2 εF) - m / (2 Λ).
```

At `m = 0` the Berry density itself vanishes, so the same formula holds without excluding the
massless cone. No infinite-cutoff limit and no `e²/h` transport prefactor are claimed in this file.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand

noncomputable section

open MeasureTheory Set
open scoped Interval

/-- Radially reduced Berry-weight density in positive-energy coordinates.

This is the result of combining `Ω_s(p) = -s m v²/(2E³)` with the radial Jacobian
`p dp = E dE / v²`; hence the velocity cancels before the energy integration. Integer power
`ε⁻²` is used so the finite-shell integral is handled directly by Mathlib's `integral_zpow`. -/
def radialBerryEnergyDensity (band : TwoBand) (m ε : ℝ) : ℝ :=
  -(bandSign band * m / 2) * ε ^ (-2 : ℤ)

/-- On an ordered shell the only pole is at zero. For zero mass the density vanishes. -/
theorem intervalIntegrable_radialBerryEnergyDensity (band : TwoBand) (m a b : ℝ)
    (ha : 0 < a ∨ m = 0) (hab : a ≤ b) :
    IntervalIntegrable (radialBerryEnergyDensity band m) volume a b := by
  rcases ha with ha | rfl
  · have h : ContinuousOn (fun ε : ℝ => ε ^ (-2 : ℤ)) (uIcc a b) :=
      continuousOn_id.zpow₀ (-2) fun ε hε => Or.inl (ha.trans_le
        ((uIcc_of_le hab ▸ hε : ε ∈ Icc a b).1)).ne'
    exact h.intervalIntegrable.const_mul _
  · unfold radialBerryEnergyDensity
    simp only [mul_zero, zero_div, neg_zero, zero_mul]
    exact intervalIntegrable_const

/-- Berry weight accumulated over a finite positive-energy shell. -/
def energyShellBerryWeight (band : TwoBand) (m ε₀ ε₁ : ℝ)
    (ha : 0 < ε₀ ∨ m = 0) (hab : ε₀ ≤ ε₁) : ℝ :=
  have _hi := intervalIntegrable_radialBerryEnergyDensity band m ε₀ ε₁ ha hab
  ∫ ε in ε₀..ε₁, radialBerryEnergyDensity band m ε

/-- Exact finite-shell Berry-weight integral for `0 < ε₀ ≤ ε₁`.

The shell avoids the singularity at zero, so the `zpow` integral at exponent `-2` applies
without introducing a derivative/NormedSpace instance into the model layer. -/
theorem energyShellBerryWeight_eq (band : TwoBand) (m ε₀ ε₁ : ℝ)
    (hε₀ : 0 < ε₀) (hord : ε₀ ≤ ε₁) :
    energyShellBerryWeight band m ε₀ ε₁ (.inl hε₀) hord =
      (bandSign band * m / 2) * (ε₁⁻¹ - ε₀⁻¹) := by
  have hzero : 0 ∉ uIcc ε₀ ε₁ := by
    rw [uIcc_of_le hord]
    intro h0
    exact (not_le_of_gt hε₀) h0.1
  have hc : ContinuousOn (fun ε : ℝ => ε ^ (-2 : ℤ)) (uIcc ε₀ ε₁) :=
    continuousOn_id.zpow₀ (-2) fun ε hε => Or.inl (fun h => hzero (h ▸ hε))
  have _hi := hc.intervalIntegrable (μ := volume)
  have _hscaled := _hi.const_mul (-(bandSign band * m / 2))
  have _hε₁ : ε₁ ≠ 0 := (hε₀.trans_le hord).ne'
  have hzpow :
      (∫ ε : ℝ in ε₀..ε₁, ε ^ (-2 : ℤ)) =
        (ε₁ ^ ((-2 : ℤ) + 1) - ε₀ ^ ((-2 : ℤ) + 1)) /
          (((-2 : ℤ) : ℝ) + 1) :=
    integral_zpow (Or.inr ⟨by norm_num, hzero⟩)
  unfold energyShellBerryWeight radialBerryEnergyDensity
  rw [intervalIntegral.integral_const_mul, hzpow]
  norm_num
  ring

/-- Zero-temperature occupation-weighted radial Berry density. The occupation is evaluated on the
actual signed band energy `s ε`, while `ε` itself remains the positive energy coordinate used by the
radial reduction. -/
def zeroTemperatureOccupiedRadialBerryEnergyDensity
    (band : TwoBand) (m fermiEnergy ε : ℝ) : ℝ :=
  zeroTemperatureOccupation fermiEnergy (bandSign band * ε) *
    radialBerryEnergyDensity band m ε

/-- The strict Fermi occupation restricts the integrable density to a measurable set. -/
theorem intervalIntegrable_occupiedBerryDensity (band : TwoBand) (m εF Λ : ℝ)
    (hΛ : |m| ≤ Λ) :
    IntervalIntegrable (zeroTemperatureOccupiedRadialBerryEnergyDensity band m εF) volume |m| Λ := by
  have h := intervalIntegrable_radialBerryEnergyDensity band m |m| Λ
    (or_iff_not_imp_right.mpr abs_pos.mpr) hΛ
  have hs : MeasurableSet {ε : ℝ | bandSign band * ε < εF} :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [intervalIntegrable_iff] at h ⊢
  convert h.indicator hs using 1
  funext ε
  simp only [zeroTemperatureOccupiedRadialBerryEnergyDensity, zeroTemperatureOccupation,
    ite_mul, one_mul, zero_mul, Set.indicator, Set.mem_ofPred_eq]

/-- Zero-temperature occupied Berry weight of one band inside the common positive-energy cutoff
interval `[|m|, Λ]`. Below the band edge the shell is empty. -/
def zeroTemperatureOccupiedBandBerryWeightCutoff
    (band : TwoBand) (m fermiEnergy Λ : ℝ) : ℝ :=
  if hΛ : |m| ≤ Λ then
    have _hi := intervalIntegrable_occupiedBerryDensity band m fermiEnergy Λ hΛ
    ∫ ε in |m|..Λ, zeroTemperatureOccupiedRadialBerryEnergyDensity band m fermiEnergy ε
  else 0

/-- Canonical zero-temperature occupied-state Berry weight at finite positive-energy cutoff. Both
bands are integrated over the same cutoff interval; the generic spectral occupation selects the
filled lower band and the occupied part of the upper band. -/
def zeroTemperatureOccupiedBerryWeightCutoff
    (m fermiEnergy Λ : ℝ) : ℝ :=
  ∑ band : TwoBand, zeroTemperatureOccupiedBandBerryWeightCutoff band m fermiEnergy Λ

private theorem radialBerryEnergyDensity_zero_mass (band : TwoBand) (ε : ℝ) :
    radialBerryEnergyDensity band 0 ε = 0 := by
  simp only [radialBerryEnergyDensity, mul_zero, zero_div, neg_zero, zero_mul]

/-- If `|m| ≤ εF ≤ Λ`, zero-temperature occupation leaves the lower-band Berry density unchanged
throughout the finite cutoff interval, with the massless endpoint handled by the vanishing density. -/
theorem zeroTemperatureOccupiedBandBerryWeightCutoff_lower_eq
    (m εF Λ : ℝ) (hmF : |m| ≤ εF) (hFΛ : εF ≤ Λ) :
    zeroTemperatureOccupiedBandBerryWeightCutoff .lower m εF Λ =
      energyShellBerryWeight .lower m |m| Λ (or_iff_not_imp_right.mpr abs_pos.mpr)
        (hmF.trans hFΛ) := by
  have _hi := intervalIntegrable_occupiedBerryDensity .lower m εF Λ (hmF.trans hFΛ)
  have _hr := intervalIntegrable_radialBerryEnergyDensity .lower m |m| Λ
    (or_iff_not_imp_right.mpr abs_pos.mpr) (hmF.trans hFΛ)
  by_cases hm : m = 0
  · have hzero (ε : ℝ) : radialBerryEnergyDensity .lower m ε = 0 := by
      rw [radialBerryEnergyDensity, hm, mul_zero, zero_div, neg_zero, zero_mul]
    simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_left (hmF.trans hFΛ),
      zeroTemperatureOccupiedRadialBerryEnergyDensity, energyShellBerryWeight, hzero, mul_zero]
  · have hmAbsPos : 0 < |m| := abs_pos.mpr hm
    have hmΛ : |m| ≤ Λ := hmF.trans hFΛ
    simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_left hmΛ, energyShellBerryWeight]
    apply intervalIntegral.integral_congr
    intro ε hε
    rw [uIcc_of_le hmΛ] at hε
    have hocc :
        zeroTemperatureOccupation εF (bandSign .lower * ε) = 1 := by
      apply zeroTemperatureOccupation_eq_one
      simp only [bandSign]
      linarith [hmAbsPos, hmF, hε.1]
    simp only [zeroTemperatureOccupiedRadialBerryEnergyDensity, hocc, one_mul]

/-- If `|m| ≤ εF ≤ Λ`, zero-temperature occupation truncates the upper-band Berry integral at
`εF`. The strict endpoint convention differs only at the singleton `{εF}`, which is invisible to
Lebesgue integration. -/
theorem zeroTemperatureOccupiedBandBerryWeightCutoff_upper_eq
    (m εF Λ : ℝ) (hmF : |m| ≤ εF) (hFΛ : εF ≤ Λ) :
    zeroTemperatureOccupiedBandBerryWeightCutoff .upper m εF Λ =
      energyShellBerryWeight .upper m |m| εF (or_iff_not_imp_right.mpr abs_pos.mpr) hmF := by
  have _hi := intervalIntegrable_occupiedBerryDensity .upper m εF Λ (hmF.trans hFΛ)
  have _hr := intervalIntegrable_radialBerryEnergyDensity .upper m |m| εF
    (or_iff_not_imp_right.mpr abs_pos.mpr) hmF
  have hΛ := intervalIntegrable_radialBerryEnergyDensity .upper m |m| Λ
    (or_iff_not_imp_right.mpr abs_pos.mpr) (hmF.trans hFΛ)
  have _hcut : IntervalIntegrable (fun ε => if ε < εF then radialBerryEnergyDensity .upper m ε else 0)
      volume |m| Λ := by
    apply _hi.congr
    intro ε _
    simp only [zeroTemperatureOccupiedRadialBerryEnergyDensity, bandSign, one_mul,
      zeroTemperatureOccupation, ite_mul, zero_mul]
  simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_left (hmF.trans hFΛ), energyShellBerryWeight]
  simpa only [zeroTemperatureOccupiedRadialBerryEnergyDensity,
    bandSign, one_mul, zeroTemperatureOccupation, ite_mul, zero_mul,
    Set.indicator, Set.mem_Iio] using
    (MeasureTheory.integral_indicator_Iio (μ := volume)
      (fun ε => radialBerryEnergyDensity .upper m ε) hmF hFΛ
      hΛ)

/-- The two signed occupations give the same integrated weight as the electron
branch at max(|m|, |μ|). Below −|m| the missing lower-band states cancel
exactly the weight removed by filling the corresponding upper-band states.
The strict occupation at ε = −μ only affects a singleton. -/
theorem zeroTemperatureOccupiedBerryWeightCutoff_eq_max (m μ Λ : ℝ) :
    zeroTemperatureOccupiedBerryWeightCutoff m μ Λ =
      zeroTemperatureOccupiedBerryWeightCutoff m (max |m| |μ|) Λ := by
  unfold zeroTemperatureOccupiedBerryWeightCutoff
  rw [sum_band, sum_band]
  by_cases hΛ : |m| ≤ Λ
  · have hi (b : TwoBand) (u : ℝ) := intervalIntegrable_occupiedBerryDensity b m u Λ hΛ
    simp only [zeroTemperatureOccupiedBandBerryWeightCutoff, dite_eq_left hΛ]
    rw [← intervalIntegral.integral_add (hi .lower μ) (hi .upper μ),
      ← intervalIntegral.integral_add (hi .lower (max |m| |μ|)) (hi .upper (max |m| |μ|))]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ ε ∂(volume : Measure ℝ), ε ≠ -μ := by simp [ae_iff]
    filter_upwards [hn] with ε hne
    rw [uIoc_of_le hΛ]
    intro hε
    have he := hε.1
    have hp := (abs_nonneg m).trans_lt he
    have hl : -ε < max |m| |μ| := (neg_neg_of_pos hp).trans_le
      ((abs_nonneg m).trans (le_max_left _ _))
    have hu : ε < max |m| |μ| ↔ ε < μ ∨ ε < -μ := by
      rw [lt_max_iff, or_iff_right (not_lt.mpr he.le), abs_eq_max_neg, lt_max_iff]
    simp only [zeroTemperatureOccupiedRadialBerryEnergyDensity, zeroTemperatureOccupation,
      bandSign, neg_one_mul, one_mul, ite_eq_left hl, hu]
    rcases lt_or_gt_of_ne hne with h | h
    · have h₁ : ¬ -ε < μ := by linarith
      have h₂ : ¬ ε < μ := by linarith
      simp only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left (Or.inr h : ε < μ ∨ ε < -μ),
        radialBerryEnergyDensity, bandSign]
      ring
    · have h₁ : -ε < μ := by linarith
      simp only [ite_eq_left h₁, one_mul, or_iff_left (not_lt.mpr h.le)]
  · simp [zeroTemperatureOccupiedBandBerryWeightCutoff, hΛ]

/-- Metallic Berry weight, including the vanishing massless endpoint. -/
def metallicBerryWeightUV (m εF : ℝ) : ℝ :=
  if εF = 0 then 0 else m / (2 * εF)

/-- The canonical occupation-derived finite-cutoff response keeps the single-cone regulator term
explicit, including the massless endpoint where both sides vanish. -/
theorem zeroTemperatureOccupiedBerryWeightCutoff_eq
    (m εF Λ : ℝ) (hmF : |m| ≤ εF) (hFΛ : εF ≤ Λ) :
    zeroTemperatureOccupiedBerryWeightCutoff m εF Λ =
      metallicBerryWeightUV m εF - metallicBerryWeightUV m Λ := by
  by_cases hm : m = 0
  · simp [metallicBerryWeightUV, zeroTemperatureOccupiedBerryWeightCutoff,
      zeroTemperatureOccupiedBandBerryWeightCutoff,
      zeroTemperatureOccupiedRadialBerryEnergyDensity, radialBerryEnergyDensity_zero_mass, hm]
  · have hmAbsPos : 0 < |m| := abs_pos.mpr hm
    unfold zeroTemperatureOccupiedBerryWeightCutoff
    rw [sum_band,
      zeroTemperatureOccupiedBandBerryWeightCutoff_lower_eq m εF Λ hmF hFΛ,
      zeroTemperatureOccupiedBandBerryWeightCutoff_upper_eq m εF Λ hmF hFΛ,
      energyShellBerryWeight_eq .lower m |m| Λ hmAbsPos (hmF.trans hFΛ),
      energyShellBerryWeight_eq .upper m |m| εF hmAbsPos hmF]
    have hmAbs0 : |m| ≠ 0 := ne_of_gt hmAbsPos
    have hF0 : εF ≠ 0 := ne_of_gt (lt_of_lt_of_le hmAbsPos hmF)
    have hΛ0 : Λ ≠ 0 := ne_of_gt (lt_of_lt_of_le hmAbsPos (hmF.trans hFΛ))
    simp [metallicBerryWeightUV, hF0, hΛ0]
    field_simp [hmAbs0, hF0, hΛ0]
    ring

end

end QuantumTheory.Models.MassiveDirac
