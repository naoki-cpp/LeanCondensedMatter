import LeanCondensedMatter.Models.MassiveDirac.Bastin.Bands
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Kinematics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
    bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m p 0 =
      (((e ^ 2 : ℝ) : ℂ)) *
        (((bandSign band * m * v ^ 2 / energy v m p 0 : ℝ) : ℂ)) * Complex.I := by
  have hblock :=
    currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator
      0 1 (oppositeBand band) e v m p 0
  simp only [oppositeBand_oppositeBand] at hblock
  have hforce := forceMatrixTraceNumerator_xy_eq (oppositeBand band) v m p 0 hE
  simp only [oppositeBand_oppositeBand] at hforce
  rw [hblock, hforce]
  simp [bandSign_oppositeBand]
  ring

/-- Common purely-imaginary current amplitude in the radial interband Bastin blocks. -/
def radialInterbandCurrentAmplitude
    (band : TwoBand) (e v m p : ℝ) (_hE : energy v m p 0 ≠ 0) : ℂ :=
  (((e ^ 2 : ℝ) : ℂ)) *
    (((bandSign band * m * v ^ 2 / energy v m p 0 : ℝ) : ℂ)) * Complex.I

/-- The radial spectator/current factor is exactly the sum of the retarded and advanced squared
opposite-band resolvents times the common radial current amplitude. -/
theorem targetCenteredInterbandSpectatorCurrentFactor_radial_eq
    (band : TwoBand) (e v m p offset broadening : ℝ)
    (hE : energy v m p 0 ≠ 0) (_hb : broadening ≠ 0) :
    targetCenteredInterbandSpectatorCurrentFactor
        band e v m p 0 (offset, broadening) =
      (((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
          (broadening : ℂ) * Complex.I)⁻¹) ^ 2 +
        ((((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) -
          (broadening : ℂ) * Complex.I)⁻¹) ^ 2) *
        radialInterbandCurrentAmplitude band e v m p hE := by
  rw [targetCenteredInterbandSpectatorCurrentFactor,
    interbandPoleRegularFactor_eq _ _ _ _ _ (Or.inr _hb)]
  unfold spectralParameter spectralParameterOfRegulator
  have hxyOpp :=
    bastinXYBandBlockTrace_opposite_source_radial (oppositeBand band) e v m p hE
  simp only [oppositeBand_oppositeBand, bandSign_oppositeBand] at hxyOpp
  rw [bastinXYBandBlockTrace_opposite_source_radial band e v m p hE,
    bandCurrentBlockTrace_swap 1 0 band (oppositeBand band) e v m p 0,
    hxyOpp]
  simp only [SpectralSide.regulator_retarded, SpectralSide.regulator_advanced]
  unfold radialInterbandCurrentAmplitude
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  generalize (((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) +
    (broadening : ℂ) * Complex.I)⁻¹ = u
  generalize (((interbandEnergyGap band v m p 0 + offset : ℝ) : ℂ) -
    (broadening : ℂ) * Complex.I)⁻¹ = w
  push_cast
  ring

/-- The norm of the common radial interband current amplitude is uniformly bounded in momentum by
`e² v²`. -/
theorem norm_radialInterbandCurrentAmplitude_le
    (band : TwoBand) (e v m p : ℝ) (hE : energy v m p 0 ≠ 0) :
    ‖radialInterbandCurrentAmplitude band e v m p hE‖ ≤ e ^ 2 * v ^ 2 := by
  unfold radialInterbandCurrentAmplitude
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
  rw [abs_div, abs_mul, abs_mul, abs_bandSign, one_mul,
    abs_of_nonneg (sq_nonneg v), abs_of_nonneg (energy_nonneg v m p 0)]
  rw [div_le_iff₀ (lt_of_le_of_ne (energy_nonneg v m p 0) (Ne.symm hE))]
  simpa only [mul_comm (energy v m p 0) (v ^ 2)] using
      mul_le_mul_of_nonneg_right (abs_mass_le_energy v m p 0) (sq_nonneg v)

/-- Explicit uniform bound for the regular radial spectator/current factor. -/
def radialInterbandSpectatorUniformBound
    (e v m radius : ℝ) (hradius : radius < 2 * |m|) : ℝ :=
  have _hne := sub_ne_zero.mpr hradius.ne'
  2 * (2 * |m| - radius)⁻¹ ^ 2 * (e ^ 2 * v ^ 2)

/-- The regular radial spectator/current factor is uniformly bounded throughout the fixed target
window, independently of momentum and broadening. -/
theorem norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
    (band : TwoBand) (e v m p offset radius broadening : ℝ)
    (hradius : radius < 2 * |m|) (hoffset : |offset| ≤ radius) :
    ‖targetCenteredInterbandSpectatorCurrentFactor
        band e v m p 0 (offset, broadening)‖ ≤
      radialInterbandSpectatorUniformBound e v m radius hradius := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hradius
    linarith [abs_nonneg offset]
  have hE : energy v m p 0 ≠ 0 := ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm)
  have hblock (b : TwoBand) :
      ‖bandCurrentBlockTrace 0 1 b (oppositeBand b) e v m p 0‖ ≤ e ^ 2 * v ^ 2 := by
    rw [bastinXYBandBlockTrace_opposite_source_radial b e v m p hE]
    exact norm_radialInterbandCurrentAmplitude_le b e v m p hE
  unfold targetCenteredInterbandSpectatorCurrentFactor radialInterbandSpectatorUniformBound
  refine norm_interbandPoleRegularFactor_le broadening
    (two_mul_abs_mass_le_abs_interbandEnergyGap band v m p 0) hradius hoffset (hblock band) ?_
  rw [bandCurrentBlockTrace_swap]
  simpa only [oppositeBand_oppositeBand] using hblock (oppositeBand band)

/-- Uniform norm bound for the complete energy-integrated radial Bastin pair. -/
def radialInterbandBastinPairUniformBound
    (e v m radius : ℝ) (hradius : radius < 2 * |m|) : ℝ :=
  2 * (radialInterbandSpectatorUniformBound e v m radius hradius * Real.pi)

/-- Radial domination uses a bounded, integrable occupation on the integration window.
This includes the strict zero-temperature Fermi step, even at the target. Unlike the
continuous-weight pole limit, this estimate alone does not identify its edge value. -/
theorem norm_targetCenteredInterbandBastinPairIntegral_radial_le
    (band : TwoBand) (e v m p radius broadening : ℝ) (occupation : ℝ → ℝ)
    (hradiusNonneg : 0 ≤ radius) (hradius : radius < 2 * |m|) (hbroadening : 0 < broadening)
    (hi : IntervalIntegrable (fun offset => (occupation (bandEnergy band v m p 0 + offset) : ℂ))
      MeasureTheory.volume (-radius) radius)
    (hoccupation : ∀ offset ∈ Set.Ioc (-radius) radius,
      ‖(occupation (bandEnergy band v m p 0 + offset) : ℂ)‖ ≤ 1) :
    ‖targetCenteredInterbandBastinPairIntegral
        band e v m p 0 radius broadening occupation hi‖ ≤
      radialInterbandBastinPairUniformBound e v m radius hradius := by
  exact norm_integral_weighted_scalarBastinBandPairContribution_targetCentered_le
    (bandEnergy (oppositeBand band) v m p 0) (bandEnergy band v m p 0)
    radius broadening (radialInterbandSpectatorUniformBound e v m radius hradius)
    (bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m p 0)
    (bandCurrentBlockTrace 1 0 band (oppositeBand band) e v m p 0)
    (fun offset => (occupation (bandEnergy band v m p 0 + offset) : ℂ))
    hradiusNonneg hbroadening (by unfold radialInterbandSpectatorUniformBound; positivity)
    hi hoccupation (fun offset hoffset =>
      norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
        band e v m p offset radius broadening hradius
        (abs_le.mpr ⟨le_of_lt hoffset.1, hoffset.2⟩))

end

end QuantumTheory.Models.MassiveDirac
