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
  bandCurrentBlockTrace μ ν band (oppositeBand band) e v m px py -
    bandCurrentBlockTrace ν μ band (oppositeBand band) e v m px py

/-- The normalized Hall antisymmetric Bastin block is the negative of `e²` times the clean Berry
curvature. -/
theorem bastinInterbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
    (band : TwoBand) (e v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    (bastinInterbandBlockDifference 0 1 band e v m px py).im /
        interbandEnergyGap band v m px py ^ 2 =
      -(e ^ 2 * berryCurvature band v m px py) := by
  have him (b : TwoBand) :
      (bandCurrentBlockTrace 0 1 (oppositeBand b) b e v m px py).im =
        -(e ^ 2 * (bandSign b * m * v ^ 2 / energy v m px py)) := by
    rw [currentBandBlockTrace_interband_eq_chargeSq_forceMatrixTraceNumerator,
      forceMatrixTraceNumerator_xy_eq b v m px py hE]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one, zero_sub, mul_neg]
  have hop := him (oppositeBand band)
  rw [oppositeBand_oppositeBand, bandSign_oppositeBand] at hop
  rw [bastinInterbandBlockDifference, bandCurrentBlockTrace_swap 1 0 band (oppositeBand band),
    Complex.sub_im, him, hop, interbandEnergyGap_eq, berryCurvature]
  rw [mul_pow, mul_pow, bandSign_sq]
  field_simp [hE]
  ring

/-- The regular Hall interband spectator/current factor written in target-centered coordinates
`(offset, broadening)`. -/
noncomputable def targetCenteredInterbandSpectatorCurrentFactor
    (band : TwoBand) (e v m px py : ℝ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  interbandPoleRegularFactor
    (interbandEnergyGap band v m px py)
    (bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m px py)
    (bandCurrentBlockTrace 1 0 band (oppositeBand band) e v m px py)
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

/-- The concrete massive-Dirac pair integral is the generic isolated
interband Bastin pole integral. -/
theorem targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    (band : TwoBand) (e v m px py radius broadening : ℝ) :
    targetCenteredInterbandBastinPairIntegral
        band e v m px py radius broadening =
      interbandBastinPoleIntegral
        (interbandEnergyGap band v m px py)
        (bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m px py)
        (bandCurrentBlockTrace 1 0 band (oppositeBand band) e v m px py)
        radius broadening := by
  simpa only [targetCenteredInterbandBastinPairIntegral, interbandBastinPoleIntegral,
    interbandPoleRegularFactorIntegral, bastinBandPairContribution, interbandEnergyGap, one_mul] using
    (integral_weighted_scalarBastinBandPairContribution_targetCentered
      (bandEnergy (oppositeBand band) v m px py) (bandEnergy band v m px py)
      radius broadening (bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m px py)
      (bandCurrentBlockTrace 1 0 band (oppositeBand band) e v m px py)
      (fun _ => 1))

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
  simp_rw [targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral]
  rw [neg_mul, neg_mul, ← mul_neg,
    ← bastinInterbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
      band e v m px py hE, bastinInterbandBlockDifference,
    ← interbandPoleRegularFactor_zero_im]
  exact tendsto_interbandBastinPoleIntegral_re _ _ _ _ hradiusPos hradius

end

end QuantumTheory.Models.MassiveDirac
