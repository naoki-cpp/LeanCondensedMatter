import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.SelfEnergy
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Continuum Born denominator analysis

The principal logarithm evaluates the common radial integral at nonzero probe energy
and signed regulator. The finite-cutoff boundary values in `Born.Boundary` distinguish the
retarded and advanced sides of the cut. Fixed-center ultraviolet divergence belongs to
`RadialResolvent`, applied to normalized coefficients in `Born.UltravioletSelfEnergy`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Radial specialization of the arbitrary-regulator Green denominator in polynomial form. -/
private theorem pauliGreenDenominatorOfRegulator_radial_eq
    (v m probeEnergy regulator p : ℝ) :
    pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator =
      spectralParameterOfRegulator probeEnergy regulator ^ 2 - (m : ℂ) ^ 2 -
        (v : ℂ) ^ 2 * (p : ℂ) ^ 2 := by
  unfold pauliGreenDenominatorOfRegulator energySq
  push_cast
  ring

/-- The arbitrary-regulator radial denominator has real part
`ε² - γ² - m² - v²p²`. -/
private theorem pauliGreenDenominatorOfRegulator_radial_re
    (v m probeEnergy regulator p : ℝ) :
    (pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator).re =
      probeEnergy ^ 2 - regulator ^ 2 - m ^ 2 - v ^ 2 * p ^ 2 := by
  rw [pauliGreenDenominatorOfRegulator_radial_eq]
  simp [spectralParameterOfRegulator, pow_two]

/-- The arbitrary-regulator radial denominator has momentum-independent imaginary part `2εγ`. -/
private theorem pauliGreenDenominatorOfRegulator_radial_im
    (v m probeEnergy regulator p : ℝ) :
    (pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator).im =
      2 * probeEnergy * regulator := by
  rw [pauliGreenDenominatorOfRegulator_radial_eq]
  simp [spectralParameterOfRegulator, pow_two]
  ring

/-- The arbitrary-regulator radial denominator norm is the square root of its explicit polynomial. -/
private theorem pauliGreenDenominatorOfRegulator_radial_norm_eq_sqrt
    (v m probeEnergy regulator p : ℝ) :
    ‖pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator‖ =
      Real.sqrt
        ((probeEnergy ^ 2 - regulator ^ 2 - m ^ 2 - v ^ 2 * p ^ 2) ^ 2 +
          (2 * probeEnergy * regulator) ^ 2) := by
  have _hn := Complex.normSq_nonneg (pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator)
  rw [Complex.norm_def]
  congr 1
  rw [Complex.normSq_apply, pauliGreenDenominatorOfRegulator_radial_re,
    pauliGreenDenominatorOfRegulator_radial_im, ← sq, ← sq]

/-- Physical-side radial real part, retained for broadening-limit consumers. -/
theorem pauliGreenDenominator_radial_re
    (side : SpectralSide) (v m probeEnergy broadening p : ℝ) :
    (pauliGreenDenominator side v m p 0 probeEnergy broadening).re =
      probeEnergy ^ 2 - broadening ^ 2 - m ^ 2 - v ^ 2 * p ^ 2 := by
  rw [pauliGreenDenominator, pauliGreenDenominatorOfRegulator_radial_re]
  cases side <;> simp [SpectralSide.regulator, SpectralSide.sign]

/-- Physical-side radial imaginary part, retained for broadening-limit consumers. -/
theorem pauliGreenDenominator_radial_im
    (side : SpectralSide) (v m probeEnergy broadening p : ℝ) :
    (pauliGreenDenominator side v m p 0 probeEnergy broadening).im =
      2 * side.sign * probeEnergy * broadening := by
  rw [pauliGreenDenominator, pauliGreenDenominatorOfRegulator_radial_im]
  cases side <;> simp [SpectralSide.regulator, SpectralSide.sign]

/-- Explicit arbitrary-regulator finite-cutoff evaluation of the shared denominator integral. -/
private theorem finiteCutoffContinuumBornDenominatorIntegralOfRegulator_eq_log_sub_log
    (v m probeEnergy regulator pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hregulator : regulator ≠ 0) :
    finiteCutoffContinuumBornDenominatorIntegralOfRegulator
        v m probeEnergy regulator pMax hregulator =
      -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        (Complex.log
            (pauliGreenDenominatorOfRegulator v m pMax 0 probeEnergy regulator) -
          Complex.log
            (pauliGreenDenominatorOfRegulator v m 0 0 probeEnergy regulator)) := by
  have hcenter :
      (spectralParameterOfRegulator probeEnergy regulator ^ 2 - (m : ℂ) ^ 2).im ≠ 0 := by
    simpa [pauliGreenDenominatorOfRegulator_radial_eq] using
      (show (pauliGreenDenominatorOfRegulator v m 0 0 probeEnergy regulator).im ≠ 0 by
        rw [pauliGreenDenominatorOfRegulator_radial_im]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hprobeEnergy) hregulator)
  have h := RadialResolvent.integral_eq_log
    v pMax (spectralParameterOfRegulator probeEnergy regulator ^ 2 - (m : ℂ) ^ 2)
    hvelocity hcenter
  simpa only [finiteCutoffContinuumBornDenominatorIntegralOfRegulator,
    continuumBornRadialDenominatorIntegrandOfRegulator,
    ← massiveDiracRadialDenominator_eq_pauliGreenDenominatorOfRegulator,
    massiveDiracRadialDenominator] using h

/-- Exact arbitrary-regulator finite-cutoff real part of the shared denominator integral. -/
private theorem finiteCutoffContinuumBornDenominatorIntegralOfRegulator_re_eq
    (v m probeEnergy regulator pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hregulator : regulator ≠ 0) :
    (finiteCutoffContinuumBornDenominatorIntegralOfRegulator
      v m probeEnergy regulator pMax hregulator).re =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        (Real.log
            ‖pauliGreenDenominatorOfRegulator v m pMax 0 probeEnergy regulator‖ -
          Real.log
            ‖pauliGreenDenominatorOfRegulator v m 0 0 probeEnergy regulator‖) := by
  rw [finiteCutoffContinuumBornDenominatorIntegralOfRegulator_eq_log_sub_log
    v m probeEnergy regulator pMax hvelocity hprobeEnergy hregulator]
  rw [show -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) =
    ((-(((2 : ℝ) * v ^ 2)⁻¹) : ℝ) : ℂ) from by push_cast; rfl]
  rw [Complex.re_ofReal_mul]
  simp [Complex.log_re]

/-- Exact arbitrary-regulator finite-cutoff real part with cutoff dependence exposed through a real
polynomial. -/
theorem finiteCutoffContinuumBornDenominatorIntegralOfRegulator_re_eq_log_sqrt_polynomial
    (v m probeEnergy regulator pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hregulator : regulator ≠ 0) :
    (finiteCutoffContinuumBornDenominatorIntegralOfRegulator
      v m probeEnergy regulator pMax hregulator).re =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        (Real.log
            (Real.sqrt
              ((probeEnergy ^ 2 - regulator ^ 2 - m ^ 2 - v ^ 2 * pMax ^ 2) ^ 2 +
                (2 * probeEnergy * regulator) ^ 2)) -
          Real.log
            (Real.sqrt
              ((probeEnergy ^ 2 - regulator ^ 2 - m ^ 2) ^ 2 +
                (2 * probeEnergy * regulator) ^ 2))) := by
  rw [finiteCutoffContinuumBornDenominatorIntegralOfRegulator_re_eq
    v m probeEnergy regulator pMax hvelocity hprobeEnergy hregulator]
  rw [pauliGreenDenominatorOfRegulator_radial_norm_eq_sqrt]
  rw [pauliGreenDenominatorOfRegulator_radial_norm_eq_sqrt]
  simp

/-- Exact arbitrary-regulator finite-cutoff imaginary part of the shared denominator integral. -/
private theorem finiteCutoffContinuumBornDenominatorIntegralOfRegulator_im_eq
    (v m probeEnergy regulator pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hregulator : regulator ≠ 0) :
    (finiteCutoffContinuumBornDenominatorIntegralOfRegulator
      v m probeEnergy regulator pMax hregulator).im =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        ((pauliGreenDenominatorOfRegulator v m pMax 0 probeEnergy regulator).arg -
          (pauliGreenDenominatorOfRegulator v m 0 0 probeEnergy regulator).arg) := by
  rw [finiteCutoffContinuumBornDenominatorIntegralOfRegulator_eq_log_sub_log
    v m probeEnergy regulator pMax hvelocity hprobeEnergy hregulator]
  rw [show -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) =
    ((-(((2 : ℝ) * v ^ 2)⁻¹) : ℝ) : ℂ) from by push_cast; rfl]
  rw [Complex.im_ofReal_mul]
  simp [Complex.log_im]

/-- Physical-side finite-cutoff real part, retained for broadening-limit consumers. -/
theorem finiteCutoffContinuumBornDenominatorIntegral_re_eq
    (side : SpectralSide) (v m probeEnergy broadening pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0) :
    have _hn (p : ℝ) : 0 < ‖pauliGreenDenominator side v m p 0 probeEnergy broadening‖ :=
      norm_pos_iff.mpr (pauliGreenDenominatorOfRegulator_ne_zero
        v m p 0 probeEnergy _ (side.regulator_ne_zero hbroadening))
    (finiteCutoffContinuumBornDenominatorIntegral
      side v m probeEnergy broadening pMax).re =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        (Real.log ‖pauliGreenDenominator side v m pMax 0 probeEnergy broadening‖ -
          Real.log ‖pauliGreenDenominator side v m 0 0 probeEnergy broadening‖) := by
  intro hn
  rw [finiteCutoffContinuumBornDenominatorIntegral_eq_ofRegulator _ _ _ _ _ _ hbroadening]
  exact finiteCutoffContinuumBornDenominatorIntegralOfRegulator_re_eq
      v m probeEnergy (side.regulator broadening) pMax hvelocity hprobeEnergy
        (side.regulator_ne_zero hbroadening)

/-- Physical-side finite-cutoff imaginary part, retained for broadening-limit consumers. -/
theorem finiteCutoffContinuumBornDenominatorIntegral_im_eq
    (side : SpectralSide) (v m probeEnergy broadening pMax : ℝ)
    (hvelocity : v ≠ 0) (hprobeEnergy : probeEnergy ≠ 0) (hbroadening : broadening ≠ 0) :
    (finiteCutoffContinuumBornDenominatorIntegral
      side v m probeEnergy broadening pMax).im =
      -(((2 : ℝ) * v ^ 2)⁻¹) *
        ((pauliGreenDenominator side v m pMax 0 probeEnergy broadening).arg -
          (pauliGreenDenominator side v m 0 0 probeEnergy broadening).arg) := by
  rw [finiteCutoffContinuumBornDenominatorIntegral_eq_ofRegulator _ _ _ _ _ _ hbroadening]
  exact finiteCutoffContinuumBornDenominatorIntegralOfRegulator_im_eq
      v m probeEnergy (side.regulator broadening) pMax hvelocity hprobeEnergy
        (side.regulator_ne_zero hbroadening)

end

end QuantumTheory.Models.MassiveDirac
