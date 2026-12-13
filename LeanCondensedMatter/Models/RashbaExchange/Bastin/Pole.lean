import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.RashbaExchange.Bastin.Bands
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Transport.Streda.InterbandPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
No diagonal/spectator limit cancellation, occupation integration, momentum
integration, or limit interchange is claimed.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand
open ContinuousLinearMap
open Filter

/-- Isolated opposite-source Bastin pair integrated over a fixed,
target-centered energy window. This is not the full Hall response. -/
noncomputable def targetCenteredInterbandBastinPairIntegral
    (params : Parameters) (band : TwoBand)
    (px py radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    bastinBandPairContribution params 0 1 (oppositeBand band) band
      px py (bandEnergy params band px py + offset) broadening

/-- The concrete isolated Rashba pair is the generic regularized
interband Bastin pole integral. -/
theorem targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    (params : Parameters) (band : TwoBand)
    (px py radius broadening : ℝ) (hbroadening : broadening ≠ 0) :
    targetCenteredInterbandBastinPairIntegral params band px py radius broadening =
      interbandBastinPoleIntegral
        (interbandEnergyGap params band px py)
        (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
          (bandProjectorOperator params band px py) (currentBoundedOperator params 0 px py)
          (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 1 px py))
        (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
          (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)
          (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py))
        radius broadening := by
  simpa only [targetCenteredInterbandBastinPairIntegral, interbandBastinPoleIntegral,
    interbandPoleRegularFactorIntegral, bastinBandPairContribution, interbandEnergyGap,
    one_mul] using
    (integral_weighted_scalarBastinBandPairContribution_targetCentered
      (bandEnergy params (oppositeBand band) px py) (bandEnergy params band px py)
      radius broadening (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
        (bandProjectorOperator params band px py) (currentBoundedOperator params 0 px py)
        (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 1 px py))
      (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
        (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)
        (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py))
      (fun _ => 1) hbroadening)

/-- Pointwise clean fixed-window limit of the *isolated* opposite-source
Bastin pair. This is the unweighted ordered-pair coefficient `-2π q² Ω_band(p)`,
not a conductivity: occupation, band summation, Hall normalization, response prefactors,
and momentum integration are not included. -/
theorem tendsto_targetCenteredInterbandBastinPairIntegral_re_berryCurvature
    (params : Parameters) (band : TwoBand) (px py radius : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0)
    (hradiusPos : 0 < radius)
    (hradius : radius < |interbandEnergyGap params band px py|) :
    Tendsto
      (fun broadening : ℝ =>
        (targetCenteredInterbandBastinPairIntegral
          params band px py radius broadening).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (-2 * Real.pi *
          (params.signedCharge ^ 2 * berryCurvature params band px py))) := by
  apply tendsto_interbandBastinPoleIntegral_re_of_eq_on_pos
    (interbandEnergyGap params band px py)
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params band px py) (currentBoundedOperator params 0 px py)
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 1 px py))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
      (bandProjectorOperator params band px py) (currentBoundedOperator params 1 px py)
      (bandProjectorOperator params (oppositeBand band) px py) (currentBoundedOperator params 0 px py))
    radius (params.signedCharge ^ 2 * berryCurvature params band px py)
    (fun broadening => targetCenteredInterbandBastinPairIntegral
      params band px py radius broadening) hradiusPos hradius
  · intro broadening hbroadening
    exact targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
      params band px py radius broadening hbroadening.ne'
  · rw [interbandPoleRegularFactor_zero_im]
    exact interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      params band px py hE

end

end QuantumTheory.Models.RashbaExchange
