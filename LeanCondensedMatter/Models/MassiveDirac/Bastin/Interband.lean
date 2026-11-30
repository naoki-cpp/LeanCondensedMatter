import LeanCondensedMatter.Models.MassiveDirac.Bastin.Limit
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Berry.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Transport.Streda.InterbandPole

set_option linter.style.header false

/-!
# Interband Bastin block antisymmetry for the massive Dirac model

At a target-band Bastin pole, the source band is the opposite band. The two current orderings are
coordinates of one direction-indexed interband block, so this module keeps them generic in
`Fin 2` and exposes their antisymmetric difference as the canonical Bastin object. The ordered
projector-first current blocks themselves are model-level spectral data owned by
`Model/OperatorSpectral`.

The imaginary part of the Hall antisymmetric block, normalized by the squared interband energy gap,
is exactly minus `e²` times the clean Berry curvature away from the Dirac degeneracy.

No energy integration, zero-broadening limit/integral interchange, or momentum integration is
performed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

/-- Antisymmetric direction exchange of the interband Bastin block at a selected target band. -/
noncomputable def bastinInterbandBlockDifference
    (μ ν : Fin 2) (band : TwoBand) (e v m px py : ℝ) : ℂ :=
  currentBandBlockTrace μ ν (oppositeBand band) band e v m px py -
    currentBandBlockTrace ν μ (oppositeBand band) band e v m px py

/-- Exchanging the two current directions reverses the sign of the interband Bastin block
difference. -/
theorem bastinInterbandBlockDifference_swap
    (μ ν : Fin 2) (band : TwoBand) (e v m px py : ℝ) :
    bastinInterbandBlockDifference ν μ band e v m px py =
      -bastinInterbandBlockDifference μ ν band e v m px py := by
  unfold bastinInterbandBlockDifference
  ring

/-- The antisymmetric interband Bastin block vanishes on equal current directions. -/
theorem bastinInterbandBlockDifference_self
    (μ : Fin 2) (band : TwoBand) (e v m px py : ℝ) :
    bastinInterbandBlockDifference μ μ band e v m px py = 0 := by
  simp [bastinInterbandBlockDifference]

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
  rw [bastinInterbandBlockDifference, currentBandBlockTrace_swap 0 1 (oppositeBand band) band,
    Complex.sub_im, sub_div]
  rw [mul_div_assoc] at hband hopp
  linarith only [hband, hopp]


/-- The regular Hall interband spectator/current factor written in target-centered coordinates
`(offset, broadening)`. -/
noncomputable def targetCenteredInterbandSpectatorCurrentFactor
    (band : TwoBand) (e v m px py : ℝ) (offsetBroadening : ℝ × ℝ) : ℂ :=
  interbandPoleRegularFactor
    (interbandEnergyGap band v m px py)
    (currentBandBlockTrace 0 1 (oppositeBand band) band e v m px py)
    (currentBandBlockTrace 1 0 (oppositeBand band) band e v m px py)
    offsetBroadening

end

end QuantumTheory.Models.MassiveDirac
