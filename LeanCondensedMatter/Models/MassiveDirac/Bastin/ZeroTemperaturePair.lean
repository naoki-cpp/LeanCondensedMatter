import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialCleanLimit
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Zero-temperature occupation-weighted interband Bastin pair

The target-centered finite-broadening interband pair is weighted by the zero-temperature
Fermi occupation. Since the occupation takes values in `{0, 1}`, the weighted pair satisfies
the same uniform radial bound as the unweighted pair. This provides a domination estimate
for momentum integration; the exact Fermi-edge limit requires a separate theorem.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open MeasureTheory QuantumTheory.Transport

/-- Target-centered interband Bastin Hall pair with the physical zero-temperature occupation
inserted before the energy integration. -/
noncomputable def targetCenteredZeroTemperatureInterbandBastinPairIntegral
    (band : TwoBand) (e v m px py fermiEnergy radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    ((zeroTemperatureOccupation fermiEnergy
        (bandEnergy band v m px py + offset) : ℝ) : ℂ) *
      bastinBandPairContribution 0 1 (oppositeBand band) band e v m px py
        (bandEnergy band v m px py + offset) broadening

/-- The complete occupation-weighted target-centered pair is uniformly bounded in radial momentum
and positive broadening by the same constant as the unweighted pair. -/
theorem norm_targetCenteredZeroTemperatureInterbandBastinPairIntegral_radial_le
    (band : TwoBand) (e v m p fermiEnergy radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|)
    (hbroadening : 0 < broadening) :
    ‖targetCenteredZeroTemperatureInterbandBastinPairIntegral
        band e v m p 0 fermiEnergy radius broadening‖ ≤
      radialInterbandBastinPairUniformBound e v m radius := by
  exact norm_integral_weighted_scalarBastinBandPairContribution_targetCentered_le
    (bandEnergy (oppositeBand band) v m p 0) (bandEnergy band v m p 0)
    radius broadening (radialInterbandSpectatorUniformBound e v m radius)
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m p 0) (currentOperator 0 e v)
      (bandProjectorOperator (oppositeBand band) v m p 0) (currentOperator 1 e v))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m p 0) (currentOperator 1 e v)
      (bandProjectorOperator (oppositeBand band) v m p 0) (currentOperator 0 e v))
    (fun offset => (zeroTemperatureOccupation fermiEnergy
      (bandEnergy band v m p 0 + offset) : ℂ))
    hradiusPos.le hbroadening (radialInterbandSpectatorUniformBound_nonneg e v m radius)
    (fun offset _ => QuantumTheory.norm_zeroTemperatureOccupation_complex_le_one
      fermiEnergy (bandEnergy band v m p 0 + offset))
    (fun offset hoffset =>
      norm_targetCenteredInterbandSpectatorCurrentFactor_radial_le
        band e v m p offset radius broadening hm hradius
        (abs_le.mpr ⟨le_of_lt hoffset.1, hoffset.2⟩))

end

end QuantumTheory.Models.MassiveDirac
