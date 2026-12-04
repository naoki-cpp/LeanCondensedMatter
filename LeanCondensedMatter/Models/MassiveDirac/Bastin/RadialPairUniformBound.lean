import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialSpectatorUniformBound
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Bastin.PairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Uniform bound for the finite-broadening radial Bastin pair

The uniform radial spectator bound can be integrated without losing the Lorentzian pole mass.
For positive broadening the Lorentzian is nonnegative, so the interval-integral norm is controlled
by the spectator constant times the exact symmetric Lorentzian mass.  Since that mass is at most
`π`, the full interband Bastin pair receives a momentum- and broadening-independent bound.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open MeasureTheory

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
