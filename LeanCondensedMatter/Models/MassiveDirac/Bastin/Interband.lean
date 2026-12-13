import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Bands
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Interband Bastin blocks and pole extraction for the massive Dirac model

At a target-band Bastin pole, the source band is the opposite band. The two current orderings are
coordinates of one direction-indexed interband block, so this module keeps them generic in
`Fin 2` and exposes their antisymmetric difference as the canonical Bastin object. The ordered
projector-first current blocks themselves are model-level spectral data owned by
`Model/OperatorSpectral`.

The imaginary part of the Hall antisymmetric block, normalized by the squared interband energy gap,
is exactly minus `e²` times the clean Berry curvature away from the Dirac degeneracy.

The fixed-window energy integral identifies the isolated interband pole and its zero-broadening
Berry-curvature weight pointwise in momentum. No momentum integration or momentum-limit
interchange is performed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

/-- Antisymmetric direction exchange of the interband Bastin block at a selected target band. -/
noncomputable def bastinInterbandBlockDifference
    (μ ν : Fin 2) (band : TwoBand) (e v m px py : ℝ) : ℂ :=
  Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
    (bandProjectorOperator band v m px py) (currentOperator μ e v)
    (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator ν e v) -
    Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m px py) (currentOperator ν e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator μ e v)

/-- The normalized Hall antisymmetric Bastin block is the negative of `e²` times the clean Berry
curvature. -/
theorem bastinInterbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
    (band : TwoBand) (e v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    (bastinInterbandBlockDifference 0 1 band e v m px py).im /
        interbandEnergyGap band v m px py ^ 2 =
      -(e ^ 2 * berryCurvature band v m px py) := by
  have hband :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_pointwiseBerryCurvature
      band e v m px py hE
  have hopp :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_pointwiseBerryCurvature
      (oppositeBand band) e v m px py hE
  rw [pointwiseBerryCurvature_xy_eq_berryCurvature band v m px py hE] at hband
  rw [pointwiseBerryCurvature_xy_eq_berryCurvature (oppositeBand band) v m px py hE] at hopp
  simp only [oppositeBand_oppositeBand, interbandEnergyGap_oppositeBand,
    berryCurvature_oppositeBand, neg_sq] at hopp
  rw [bastinInterbandBlockDifference, Algebra.projectorBlockTrace_swap
      (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm
      (bandProjectorOperator band v m px py) (currentOperator 1 e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 0 e v),
    Complex.sub_im, sub_div]
  rw [mul_div_assoc] at hband hopp
  linarith only [hband, hopp]


/-- The regular Hall interband spectator/current factor written in target-centered coordinates
`(offset, broadening)`. -/
noncomputable def targetCenteredInterbandSpectatorCurrentFactor
    (band : TwoBand) (e v m px py : ℝ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  interbandPoleRegularFactor
    (interbandEnergyGap band v m px py)
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m px py) (currentOperator 0 e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 1 e v))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m px py) (currentOperator 1 e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 0 e v))
    offsetBroadening

/-! ## Fixed-window interband pole extraction -/

open Filter

/-- Fixed target-centered energy-window integral of the interband Bastin Hall pair whose source is
the opposite band and whose target is `band`. -/
noncomputable def targetCenteredInterbandBastinPairIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ) : ℂ :=
  ∫ offset in -radius..radius,
    bastinBandPairContribution 0 1 (oppositeBand band) band e v m px py
      (bandEnergy band v m px py + offset) broadening

/-- At nonzero broadening, the concrete massive-Dirac pair integral is the generic isolated
interband Bastin pole integral. -/
theorem targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ)
    (hbroadening : broadening ≠ 0) :
    targetCenteredInterbandBastinPairIntegral
        band e v m px py radius broadening =
      interbandBastinPoleIntegral
        (interbandEnergyGap band v m px py)
        (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
          (bandProjectorOperator band v m px py) (currentOperator 0 e v)
          (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 1 e v))
        (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
          (bandProjectorOperator band v m px py) (currentOperator 1 e v)
          (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 0 e v))
        radius broadening := by
  simpa only [targetCenteredInterbandBastinPairIntegral, interbandBastinPoleIntegral,
    interbandPoleRegularFactorIntegral, bastinBandPairContribution, interbandEnergyGap, one_mul] using
    (integral_weighted_scalarBastinBandPairContribution_targetCentered
      (bandEnergy (oppositeBand band) v m px py) (bandEnergy band v m px py)
      radius broadening (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
        (bandProjectorOperator band v m px py) (currentOperator 0 e v)
        (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 1 e v))
      (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
        (bandProjectorOperator band v m px py) (currentOperator 1 e v)
        (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 0 e v))
      (fun _ => 1) hbroadening)

/-! ## Berry-curvature form of the extracted pole -/

/-- The real part of the extracted interband Bastin pair converges pointwise to
`-2π e² Ω_n(p)`. The analytic real-part pole limit is generic; this specialization supplies only
the massive-Dirac Berry-curvature identification. -/
theorem tendsto_targetCenteredInterbandBastinPairIntegral_re_berryCurvature
    (band : TwoBand) (e v m px py radius : ℝ)
    (hE : energy v m px py ≠ 0)
    (hradiusPos : 0 < radius)
    (hradius : radius < |interbandEnergyGap band v m px py|) :
    Tendsto
      (fun broadening : ℝ =>
        (targetCenteredInterbandBastinPairIntegral
          band e v m px py radius broadening).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2 * Real.pi * (e ^ 2 * berryCurvature band v m px py))) := by
  apply tendsto_interbandBastinPoleIntegral_re_of_eq_on_pos
    (interbandEnergyGap band v m px py)
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m px py) (currentOperator 0 e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 1 e v))
    (Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
      (bandProjectorOperator band v m px py) (currentOperator 1 e v)
      (bandProjectorOperator (oppositeBand band) v m px py) (currentOperator 0 e v))
    radius (e ^ 2 * berryCurvature band v m px py)
    (fun broadening => targetCenteredInterbandBastinPairIntegral
      band e v m px py radius broadening) hradiusPos hradius
  · intro broadening hbroadening
    exact targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
      band e v m px py radius broadening hbroadening.ne'
  · rw [interbandPoleRegularFactor_zero_im]
    exact bastinInterbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      band e v m px py hE

end

end QuantumTheory.Models.MassiveDirac
