import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Kinematics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanCondensedMatter.Models.MassiveDirac.Bastin.PairIntegral
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Uniform radial bounds for the massive-Dirac Bastin pair

The radial interband blocks have opposite imaginary amplitudes, so the regular spectator factor
is a sum of squared retarded and advanced resolvents times one current amplitude.
The bounds `|m| / E ≤ 1` and `radius < 2|m|` control the amplitude and resolvents uniformly.
Integrating the Lorentzian pole then gives a momentum- and broadening-independent bound on the
energy-integrated pair for the finite-radial dominated-convergence argument.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open MeasureTheory

/-- The natural radial `x-y` Bastin block at a target-band pole is purely imaginary. -/
theorem bastinXYBandBlockTrace_opposite_source_radial
    (band : TwoBand) (e v m p : ℝ) (hE : energy v m p 0 ≠ 0) :
    currentBandBlockTrace 0 1 (oppositeBand band) band e v m p 0 =
      (((e ^ 2 : ℝ) : ℂ)) *
        (((bandSign band * m * v ^ 2 / energy v m p 0 : ℝ) : ℂ)) * Complex.I := by
  have hblock :=
    currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator
      0 1 (oppositeBand band) e v m p 0
  simp only [oppositeBand_oppositeBand] at hblock
  rw [hblock, forceMatrixTraceNumerator_xy_eq (oppositeBand band) v m p 0 hE]
  simp [bandSign_oppositeBand]
  ring

/-- Common purely-imaginary current amplitude in the radial interband Bastin blocks. -/
def radialInterbandCurrentAmplitude
    (band : TwoBand) (e v m p : ℝ) : ℂ :=
  (((e ^ 2 : ℝ) : ℂ)) *
    (((bandSign band * m * v ^ 2 / energy v m p 0 : ℝ) : ℂ)) * Complex.I

/-- The radial spectator/current factor is exactly the sum of the retarded and advanced squared
opposite-band resolvents times the common radial current amplitude. -/
theorem targetCenteredInterbandSpectatorCurrentFactor_radial_eq
    (band : TwoBand) (e v m p offset broadening : ℝ)
    (hE : energy v m p 0 ≠ 0) :
    targetCenteredInterbandSpectatorCurrentFactor
        band e v m p 0 (offset, broadening) =
      (((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
          (broadening : ℂ) * Complex.I)⁻¹) ^ 2 +
        ((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) -
          (broadening : ℂ) * Complex.I)⁻¹) ^ 2) *
        radialInterbandCurrentAmplitude band e v m p := by
  rw [targetCenteredInterbandSpectatorCurrentFactor]
  unfold interbandPoleRegularFactor
  dsimp
  rw [targetCenteredSourceCoefficient_eq
      .retarded (interbandEnergyGap band v m p 0) offset broadening,
    targetCenteredSourceCoefficient_eq
      .advanced (interbandEnergyGap band v m p 0) offset broadening]
  have hxyOpp :=
    bastinXYBandBlockTrace_opposite_source_radial (oppositeBand band) e v m p hE
  simp only [oppositeBand_oppositeBand, bandSign_oppositeBand] at hxyOpp
  rw [bastinXYBandBlockTrace_opposite_source_radial band e v m p hE,
    currentBandBlockTrace_swap 0 1 (oppositeBand band) band,
    hxyOpp]
  simp only [SpectralSide.regulator_retarded, SpectralSide.regulator_advanced]
  unfold radialInterbandCurrentAmplitude
  push_cast
  ring


/-- The real coefficient of the radial current amplitude is bounded by `v²`; the mass-magnitude to
energy ratio cannot exceed one. -/
private theorem abs_radialInterbandCurrentCoefficient_le_velocity_sq
    (band : TwoBand) (v m p : ℝ) :
    |bandSign band * m * v ^ 2 / energy v m p 0| ≤ v ^ 2 := by
  rw [abs_div, abs_mul, abs_mul, abs_bandSign, one_mul,
    abs_of_nonneg (sq_nonneg v), abs_of_nonneg (energy_nonneg v m p 0)]
  by_cases hE : energy v m p 0 = 0
  · simpa [hE] using sq_nonneg v
  · rw [div_le_iff₀ (lt_of_le_of_ne (energy_nonneg v m p 0) (Ne.symm hE))]
    simpa only [mul_comm (energy v m p 0) (v ^ 2)] using
      mul_le_mul_of_nonneg_right (abs_mass_le_energy v m p 0) (sq_nonneg v)

/-- The norm of the common radial interband current amplitude is uniformly bounded in momentum by
`e² v²`. -/
theorem norm_radialInterbandCurrentAmplitude_le
    (band : TwoBand) (e v m p : ℝ) :
    ‖radialInterbandCurrentAmplitude band e v m p‖ ≤ e ^ 2 * v ^ 2 := by
  have hcoeff :=
    abs_radialInterbandCurrentCoefficient_le_velocity_sq band v m p
  unfold radialInterbandCurrentAmplitude
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
  exact mul_le_mul_of_nonneg_left hcoeff (sq_nonneg e)

/-- Momentum-independent separation between a target-centered window and the opposite-band pole. -/
def radialBastinMassWindowMargin (m radius : ℝ) : ℝ :=
  2 * |m| - radius

/-- The mass-window margin is a lower bound for the shifted real interband denominator at every
radial momentum. -/
theorem radialBastinMassWindowMargin_le_abs_gap_add_offset
    (band : TwoBand) (v m p offset radius : ℝ)
    (hoffset : |offset| ≤ radius) :
    radialBastinMassWindowMargin m radius ≤
      |interbandEnergyGap band v m p 0 + offset| := by
  have hgap : 2 * |m| ≤ |interbandEnergyGap band v m p 0| :=
    two_mul_abs_mass_le_abs_interbandEnergyGap band v m p 0
  have hshift :=
    QuantumTheory.Transport.abs_gap_sub_radius_le_abs_gap_add_offset
      (interbandEnergyGap band v m p 0) offset radius hoffset
  unfold radialBastinMassWindowMargin
  linarith

/-- The real separation lower-bounds the norm of either physical spectral-side
spectator denominator, for arbitrary broadening. -/
private theorem radialBastinMassWindowMargin_le_norm_spectralDenominator
    (side : SpectralSide) (band : TwoBand) (v m p offset radius broadening : ℝ)
    (hoffset : |offset| ≤ radius) :
    radialBastinMassWindowMargin m radius ≤
      ‖((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
        (((side.regulator broadening : ℝ) : ℂ) * Complex.I)‖ := by
  have hreal := radialBastinMassWindowMargin_le_abs_gap_add_offset
    band v m p offset radius hoffset
  have hre := Complex.abs_re_le_norm
    (((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
      (((side.regulator broadening : ℝ) : ℂ) * Complex.I))
  exact hreal.trans (by simpa using hre)

/-- Either physical spectral-side opposite-band resolvent is uniformly bounded by the
inverse mass-window margin. -/
theorem norm_radialSpectatorResolvent_le_inv_margin
    (side : SpectralSide) (band : TwoBand) (v m p offset radius broadening : ℝ)
    (hradius : radius < 2 * |m|) (hoffset : |offset| ≤ radius) :
    ‖((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
        (((side.regulator broadening : ℝ) : ℂ) * Complex.I))⁻¹)‖ ≤
      (radialBastinMassWindowMargin m radius)⁻¹ := by
  have hmargin : 0 < radialBastinMassWindowMargin m radius :=
    sub_pos.mpr hradius
  have hden := radialBastinMassWindowMargin_le_norm_spectralDenominator
    side band v m p offset radius broadening hoffset
  have hnorm : 0 <
      ‖((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
        (((side.regulator broadening : ℝ) : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le hmargin hden
  rw [norm_inv, inv_le_inv₀ hnorm hmargin]
  exact hden

/-- Explicit uniform bound for the regular radial spectator/current factor. -/
def radialInterbandSpectatorUniformBound
    (e v m radius : ℝ) : ℝ :=
  2 * (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 * (e ^ 2 * v ^ 2)

/-- The explicit spectator bound is nonnegative. -/
theorem radialInterbandSpectatorUniformBound_nonneg
    (e v m radius : ℝ) :
    0 ≤ radialInterbandSpectatorUniformBound e v m radius := by
  unfold radialInterbandSpectatorUniformBound
  positivity

/-- The regular radial spectator/current factor is uniformly bounded throughout the fixed target
window, independently of momentum and broadening. -/
theorem norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
    (band : TwoBand) (e v m p offset radius broadening : ℝ)
    (hm : m ≠ 0) (hradius : radius < 2 * |m|) (hoffset : |offset| ≤ radius) :
    ‖targetCenteredInterbandSpectatorCurrentFactor
        band e v m p 0 (offset, broadening)‖ ≤
      radialInterbandSpectatorUniformBound e v m radius := by
  have hE : energy v m p 0 ≠ 0 := ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm)
  rw [targetCenteredInterbandSpectatorCurrentFactor_radial_eq
    band e v m p offset broadening hE]
  let r : ℂ :=
    ((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
      (broadening : ℂ) * Complex.I)⁻¹)
  let a : ℂ :=
    ((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) -
      (broadening : ℂ) * Complex.I)⁻¹)
  let A : ℂ := radialInterbandCurrentAmplitude band e v m p
  have hr : ‖r‖ ≤ (radialBastinMassWindowMargin m radius)⁻¹ := by
    dsimp [r]
    simpa only [SpectralSide.regulator_retarded] using
      norm_radialSpectatorResolvent_le_inv_margin
        .retarded band v m p offset radius broadening hradius hoffset
  have ha : ‖a‖ ≤ (radialBastinMassWindowMargin m radius)⁻¹ := by
    dsimp [a]
    simpa [SpectralSide.regulator_advanced, sub_eq_add_neg] using
      norm_radialSpectatorResolvent_le_inv_margin
        .advanced band v m p offset radius broadening hradius hoffset
  have hr2 : ‖r ^ 2‖ ≤ (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg r) hr 2
  have ha2 : ‖a ^ 2‖ ≤ (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) ha 2
  have hsum :
      ‖r ^ 2 + a ^ 2‖ ≤ 2 * (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := by
    calc
      ‖r ^ 2 + a ^ 2‖ ≤ ‖r ^ 2‖ + ‖a ^ 2‖ := norm_add_le _ _
      _ ≤ (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 +
          (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := add_le_add hr2 ha2
      _ = 2 * (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := by ring
  have hA : ‖A‖ ≤ e ^ 2 * v ^ 2 := by
    dsimp [A]
    exact norm_radialInterbandCurrentAmplitude_le band e v m p
  have hupper : 0 ≤ 2 * (radialBastinMassWindowMargin m radius)⁻¹ ^ 2 := by
    positivity
  change ‖(r ^ 2 + a ^ 2) * A‖ ≤ radialInterbandSpectatorUniformBound e v m radius
  rw [norm_mul]
  calc
    ‖r ^ 2 + a ^ 2‖ * ‖A‖ ≤
        (2 * (radialBastinMassWindowMargin m radius)⁻¹ ^ 2) * (e ^ 2 * v ^ 2) :=
      mul_le_mul hsum hA (norm_nonneg A) hupper
    _ = radialInterbandSpectatorUniformBound e v m radius := by
      rfl

/-- Uniform norm bound for the complete energy-integrated radial Bastin pair. -/
def radialInterbandBastinPairUniformBound
    (e v m radius : ℝ) : ℝ :=
  2 * (radialInterbandSpectatorUniformBound e v m radius * Real.pi)

/-- The pair bound is nonnegative. -/
theorem radialInterbandBastinPairUniformBound_nonneg
    (e v m radius : ℝ) :
    0 ≤ radialInterbandBastinPairUniformBound e v m radius := by
  unfold radialInterbandBastinPairUniformBound
  have hC := radialInterbandSpectatorUniformBound_nonneg e v m radius
  have hpi := Real.pi_pos.le
  positivity

/-- Uniform norm bound for the complete target-centered interband Bastin pair on the radial axis. -/
theorem norm_targetCenteredInterbandBastinPairIntegral_radial_le
    (band : TwoBand) (e v m p radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|)
    (hbroadening : 0 < broadening) :
    ‖targetCenteredInterbandBastinPairIntegral
        band e v m p 0 radius broadening‖ ≤
      radialInterbandBastinPairUniformBound e v m radius := by
  simpa only [targetCenteredInterbandBastinPairIntegral, bastinBandPairContribution,
    radialInterbandBastinPairUniformBound, one_mul] using
    (norm_integral_weighted_scalarBastinBandPairContribution_targetCentered_le
      (bandEnergy (oppositeBand band) v m p 0) (bandEnergy band v m p 0)
      radius broadening (radialInterbandSpectatorUniformBound e v m radius)
      (currentBandBlockTrace 0 1 (oppositeBand band) band e v m p 0)
      (currentBandBlockTrace 1 0 (oppositeBand band) band e v m p 0)
      (fun _ => 1) hradiusPos.le hbroadening (radialInterbandSpectatorUniformBound_nonneg e v m radius)
      (fun _ _ => by simp)
      (fun offset hoffset =>
        norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
          band e v m p offset radius broadening hm hradius
          (abs_le.mpr ⟨le_of_lt hoffset.1, hoffset.2⟩)))

end

end QuantumTheory.Models.MassiveDirac
