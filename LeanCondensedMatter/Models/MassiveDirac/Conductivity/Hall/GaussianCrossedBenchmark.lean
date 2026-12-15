import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.AnalyticWronskian
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.RadialMoments
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossingDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gaussian crossed Hall benchmark identities

For scalar Gaussian white noise, [Ado et al., Eqs. (12a–c)](https://arxiv.org/pdf/1504.03658#page=4)
give the non-crossing terms. Adding [Eq. (17)](https://arxiv.org/pdf/1504.03658#page=5)
to Eq. (12c) yields the full skew term. This restores the factor `m` missing in the
displayed arXiv v3 Eq. (18) and makes the result odd under mass reversal.
The [correlated-disorder calculation, Eqs. (46)–(48)](https://arxiv.org/pdf/1710.09354#page=8)
confirms this total Hall response for a constant disorder correlator, not for all Gaussian disorder.

The vanishing Ψ in Eq. (17) is specific to this benchmark. Nothing here evaluates
the regulated X/Ψ integrals or passes to a physical disorder or broadening limit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open BesselSecondKind BesselRadialMoments
open MeasureTheory
open scoped Interval

/-- Adding the crossed target to the non-crossing conductivity yields Ado et al., Eq. (4). -/
theorem nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark
    (e hbar m probeEnergy : ℝ) :
    nonCrossingHallConductivity e hbar m probeEnergy +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  unfold nonCrossingHallConductivity
  ring

/-- The full skew benchmark is the sum of the non-crossing skew and crossed X targets. -/
theorem whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    (e hbar m probeEnergy : ℝ) (hprobe : probeEnergy ≠ 0) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) * (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(e ^ 2 / planckConstantFromReduced hbar) *
          (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  field_simp [hprobe, hden]
  ring

/-- In the strict metallic regime with nonzero mass and charge, adding the
closed X target reverses the sign of the non-crossing skew benchmark
(Ado et al., Fig. 4 and Eqs. (12c), (17)). This statement concerns skew
scattering, not the total Hall conductivity or a regulated integral. -/
theorem nonCrossingSkew_mul_whiteNoiseSkew_neg
    (e hbar m probeEnergy : ℝ) (he : e ≠ 0) (hhbar : 0 < hbar)
    (hm : m ≠ 0) (hmetal : |m| < probeEnergy) :
    let nonCrossing := -(e ^ 2 / planckConstantFromReduced hbar) *
      (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
        (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))
    let crossed := (4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)
    nonCrossing * (nonCrossing + crossed) < 0 := by
  have hp : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by nlinarith [sq_abs m, abs_nonneg m]
  dsimp only
  rw [← whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget e hbar m probeEnergy hp.ne']
  unfold planckConstantFromReduced
  field_simp
  rw [mul_zero, neg_lt_zero]
  positivity

/-- Intrinsic, side-jump and full skew terms reconstruct the white-noise Hall benchmark. -/
theorem intrinsic_add_sideJump_add_skew_eq_whiteNoiseHallBenchmark
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0)
    (hprobe : probeEnergy ≠ 0) :
    intrinsicHallConductivity e hbar m probeEnergy +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (2 * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))) +
        (e ^ 2 / planckConstantFromReduced hbar) *
          (m * (probeEnergy ^ 2 - m ^ 2) *
            (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  rw [whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    e hbar m probeEnergy hprobe]
  rw [← nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark]
  rw [nonCrossingHallConductivity_eq_ado_eq12_sum e hbar m probeEnergy hhbar hprobe]
  exact (add_assoc _ _ _).symm

/-- The white-noise Hall benchmark is odd under mass reversal.

Unlike a bare transcription of the displayed arXiv-v3 Eq. (18), the
reconstructed mechanism sum obeys the expected mass-reversal parity. -/
theorem whiteNoiseHallBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) :
    -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * (-m) ^ 3 /
          (probeEnergy ^ 2 + 3 * (-m) ^ 2) ^ 2) =
      - (-(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) := by
  ring

/-- The corrected skew-scattering benchmark inferred from Eqs. (12c) and (17)
is odd under mass reversal. -/
theorem whiteNoiseSkewBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        ((-m) * (probeEnergy ^ 2 - (-m) ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * (-m) ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * (-m) ^ 2) ^ 2)) =
      - ((e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) := by
  ring

/-- The X reference integral in Ado et al., Eq. (16a), tends to Eq. (17).
The Bessel moment has limit `1/π`, cancelling the extra `π` in Eq. (16a).
This does not identify the reference integral with the regulated X trace. -/
theorem adoCrossedXConcreteBesselReference_tendsto_benchmark
    (e hbar m probeEnergy : ℝ) :
    let factor : ℂ := ↑((4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ)
    Filter.Tendsto
      (fun R : ℝ => (Real.pi : ℂ) * factor *
          (∫ r in (0 : ℝ)..R,
            Complex.besselJ 1 (r : ℂ) ^ 2 *
              (Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
                Complex.besselJ 0 (r : ℂ) * besselY1Series (r : ℂ))))
      Filter.atTop (nhds factor) := by
  intro factor
  have hfactor : (Real.pi : ℂ) * factor * ((1 / Real.pi : ℝ) : ℂ) = factor := by
    rw [mul_right_comm, ← Complex.ofReal_mul, mul_one_div_cancel Real.pi_ne_zero,
      Complex.ofReal_one, one_mul]
  simpa only [hfactor] using
    (tendsto_integral_wronskianBesselIntegrand_one_div_pi
      _ _ realWronskianCondition_concreteSeries).const_mul ((Real.pi : ℂ) * factor)

end

end QuantumTheory.Models.MassiveDirac
