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
A real occupation continuous on the fixed energy window may be included in
the target-pole limit. The source-resonant pair is not treated.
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
    (px py radius broadening : ℝ) :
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
      (fun _ => 1))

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
  simp_rw [targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral]
  rw [neg_mul, neg_mul, ← mul_neg,
    ← interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      params band px py hE,
    ← interbandPoleRegularFactor_zero_im]
  exact tendsto_interbandBastinPoleIntegral_re _ _ _ _ hradiusPos hradius

/-- Continuous real occupation multiplies the isolated ordered-pair limit by
`occupation (E_target)`. The compact energy window is centered on the target and excludes
the opposite band. This does not control the reversed, source-resonant pair or any Fermi
edge crossing the window. -/
theorem tendsto_integral_weighted_targetCenteredBastinBandPairContribution_re_berryCurvature
    (params : Parameters) (band : TwoBand) (px py radius : ℝ) (occupation : ℝ → ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0)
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
  let target := bandEnergy params band px py
  let source := bandEnergy params (oppositeBand band) px py
  let weight (offset : ℝ) : ℂ := (occupation (target + offset) : ℂ)
  have hweight : ContinuousOn weight (Set.Icc (-radius) radius) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    refine hoccupation.comp (continuous_const.add continuous_id).continuousOn ?_
    intro offset hoffset
    exact ⟨by dsimp [target]; linarith [hoffset.1], by dsimp [target]; linarith [hoffset.2]⟩
  let block (μ ν : Fin 2) := Algebra.projectorBlockTrace
    (finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2)))
    (bandProjectorOperator params band px py) (currentBoundedOperator params μ px py)
    (bandProjectorOperator params (oppositeBand band) px py)
    (currentBoundedOperator params ν px py)
  have hlimit := tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered
    source target radius (block 0 1) (block 1 0) weight hradiusPos hradius hweight
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlimit
  have hfactor :=
    (interbandPoleRegularFactor_zero_im (target - source) (block 0 1) (block 1 0)).trans
      (interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature params band px py hE)
  have hpole :
      (((-2 * Complex.I) * (Real.pi • (weight 0 *
        interbandPoleRegularFactor (target - source) (block 0 1) (block 1 0) (0, 0)))).re) =
        -2 * Real.pi * (params.signedCharge ^ 2 * berryCurvature params band px py) *
          occupation target := by
    simp [weight, Complex.mul_re, Complex.mul_im, hfactor]
    ring
  rw [hpole] at hre
  simpa only [Function.comp_def, weight, block, target, source, bastinBandPairContribution] using hre

end

end QuantumTheory.Models.RashbaExchange
