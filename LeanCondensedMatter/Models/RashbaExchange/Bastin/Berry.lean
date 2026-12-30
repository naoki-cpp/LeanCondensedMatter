import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.RashbaExchange.Model.OperatorSpectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.RashbaExchange.Current
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Rashba-exchange Bastin projector blocks and Berry curvature

The finite-broadening Bastin kernel and the clean Berry-curvature layer are connected through the
same gauge-free two-band projectors.  The physical current is `j = q v`, so every interband
current block carries the explicit factor `q²`.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open ContinuousLinearMap
open QuantumTheory.Transport QuantumTheory.TwoBand

/-- Normalizing the interband current block by the squared energy gap reproduces `q²` times the
closed Rashba-exchange Berry curvature. -/
theorem two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
    (params : Parameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    2 * (currentBandBlockTrace params 0 1 band (oppositeBand band) px py).im /
        interbandEnergyGap params band px py ^ 2 =
      params.signedCharge ^ 2 * berryCurvature params band px py := by
  have hblock : currentBandBlockTrace params 0 1 band (oppositeBand band) px py = _ :=
    projectorBlockTrace_toEuclideanCLM_smul params.signedCharge
      (bandProjector params (oppositeBand band) px py) (velocityOperator params 0 px py)
      (bandProjector params band px py) (velocityOperator params 1 px py)
  rw [hblock]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [← forceMatrixBerryCurvature_eq_berryCurvature params band px py hE]
  unfold forceMatrixBerryCurvature BerryGeometry.interbandBerryWeight
  ring

/-- The antisymmetric imaginary current block for a target band, normalized
by its squared interband gap, is minus signed-charge-squared Berry curvature. -/
theorem interbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
    (params : Parameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    (currentBandBlockTrace params 0 1 (oppositeBand band) band px py -
      currentBandBlockTrace params 1 0 (oppositeBand band) band px py).im /
        interbandEnergyGap params band px py ^ 2 =
      -(params.signedCharge ^ 2 * berryCurvature params band px py) := by
  have hband :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
      params band px py hE
  have hopp :=
    two_mul_currentBandBlockTrace_interband_im_div_gap_sq_eq_chargeSq_berryCurvature
      params (oppositeBand band) px py hE
  simp only [oppositeBand_oppositeBand, interbandEnergyGap_oppositeBand,
    berryCurvature_oppositeBand, neg_sq] at hopp
  rw [currentBandBlockTrace_swap params 1 0 (oppositeBand band) band,
    Complex.sub_im, sub_div]
  rw [mul_div_assoc] at hband hopp
  linarith only [hband, hopp]

end

end QuantumTheory.Models.RashbaExchange
