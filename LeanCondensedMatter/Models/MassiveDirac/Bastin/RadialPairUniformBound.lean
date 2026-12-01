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

open QuantumTheory.Transport

open MeasureTheory

/-- The Lorentzian-weighted radial spectator integrand inherits the uniform spectator bound. -/
theorem norm_lorentzian_mul_targetCenteredInterbandSpectatorCurrentFactor_radial_le
    (band : TwoBand) (e v m p offset radius broadening : ℝ)
    (hm : m ≠ 0) (hradius : radius < 2 * |m|) (hoffset : |offset| ≤ radius)
    (hbroadening : 0 ≤ broadening) :
    ‖(Lorentzian.spectralKernel offset broadening : ℂ) *
        targetCenteredInterbandSpectatorCurrentFactor
          band e v m p 0 (offset, broadening)‖ ≤
      radialInterbandSpectatorUniformBound e v m radius *
        Lorentzian.spectralKernel offset broadening := by
  exact Lorentzian.norm_spectralKernel_mul_le offset broadening
    (radialInterbandSpectatorUniformBound e v m radius) _ hbroadening
    (norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
      band e v m p offset radius broadening hm hradius hoffset)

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
  rw [targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    band e v m p 0 radius broadening hbroadening.ne']
  unfold interbandBastinPoleIntegral interbandPoleRegularFactorIntegral
    radialInterbandBastinPairUniformBound
  have hfactor : ‖(-2 * Complex.I : ℂ)‖ = 2 := by norm_num
  rw [← hfactor]
  apply Lorentzian.norm_const_mul_integral_le_mul_pi_of_spectralKernel_bound
    _ _ radius broadening (radialInterbandSpectatorUniformBound e v m radius)
    hradiusPos.le hbroadening.ne' (radialInterbandSpectatorUniformBound_nonneg e v m radius)
  intro offset hoffset
  exact norm_lorentzian_mul_targetCenteredInterbandSpectatorCurrentFactor_radial_le
    band e v m p offset radius broadening hm hradius
    (abs_le.mpr ⟨le_of_lt hoffset.1, hoffset.2⟩) hbroadening.le

end

end QuantumTheory.Models.MassiveDirac
