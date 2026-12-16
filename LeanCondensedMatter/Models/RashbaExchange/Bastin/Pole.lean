import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.RashbaExchange.Bastin.Bands
import LeanCondensedMatter.Models.RashbaExchange.Bastin.Berry
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Rashba-exchange isolated interband Bastin pole and Berry curvature

For a selected target band, keep only its opposite-source Bastin band pair.
The target resolvent difference provides the Lorentzian pole, while the
opposite-source resolvent squares and ordered charge-current blocks form
the regular spectator. The generic interband-pole theorem controls the
fixed target-centered energy window and positive-broadening limit.

This proves a pointwise-in-momentum *isolated pair* limit, not a limit of
the complete Bastin response. The trace-cyclicity and Berry-current-block
identities are upstream in `Current` and `Bastin/Berry`, respectively.
A real occupation continuous on the fixed energy window may be included in
the target-pole limit. The source-resonant pair is not treated.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open ContinuousLinearMap
open Filter

/-- Continuous real occupation multiplies the isolated ordered-pair limit by
`occupation (E_target)`. The compact energy window is centered on the target and excludes
the opposite band. This does not control the reversed, source-resonant pair or any Fermi
edge crossing the window. -/
theorem tendsto_integral_weighted_targetCenteredBastinBandPairContribution_re_berryCurvature
    (params : Parameters) (band : TwoBand) (px py radius : ℝ) (occupation : ℝ → ℝ)
    (hradiusPos : 0 < radius)
    (hradius : radius < |interbandEnergyGap params band px py|)
    (hoccupation : ContinuousOn occupation
      (Set.Icc (bandEnergy params band px py - radius) (bandEnergy params band px py + radius))) :
    Tendsto
      (fun broadening : ℝ =>
        (∫ offset in -radius..radius,
          (occupation (bandEnergy params band px py + offset) : ℂ) *
            bastinBandPairContribution params 0 1 (oppositeBand band) band
              px py (bandEnergy params band px py + offset) broadening).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params band px py) *
        occupation (bandEnergy params band px py))) := by
  have hE : spinOrbitEnergy params px py ≠ 0 := by
    intro h
    have hgap := hradiusPos.trans hradius
    simp [interbandEnergyGap, bandEnergy, h] at hgap
  let target := bandEnergy params band px py
  let source := bandEnergy params (oppositeBand band) px py
  let block (μ ν : Fin 2) := Algebra.projectorBlockTrace
    (finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
    (bandProjectorOperator params band px py) (currentBoundedOperator params μ px py)
    (bandProjectorOperator params (oppositeBand band) px py)
    (currentBoundedOperator params ν px py)
  rw [neg_mul, neg_mul, ← mul_neg,
    ← interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      params band px py hE]
  exact tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered_re
    source target radius (block 0 1) (block 1 0) occupation hradiusPos hradius hoccupation

end

end QuantumTheory.Models.RashbaExchange
