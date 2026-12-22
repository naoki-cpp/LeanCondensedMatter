import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalSameSide
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.HallZeroBroadeningIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limits of the zero-broadening Středa momentum integrals

After taking the fixed-disorder zero-broadening boundary, the scaled longitudinal response
and the ordered transverse response have finite one-sided weak-disorder limits. The former
uses the longitudinal ladder action and same-side endpoint limit; the latter retains the
first nonvanishing transverse ladder coefficient. The cutoff remains fixed beyond the
metallic shell, and conductivity normalization remains downstream.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

namespace FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

/-- After the fixed-cutoff zero-broadening boundary is formed, multiplying the longitudinal Středa
momentum integral by the disorder strength gives a finite weak-disorder limit. -/
theorem tendsto_disorder_mul_momentum_integral
    (e v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        (disorderStrength : ℂ) *
          finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
            e v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (2 * ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) ^ 2 *
          (((momentumMeasurePrefactor hbar : ℝ) : ℂ))⁻¹ *
          (((probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ))) := by
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  have hmeasure : (momentumMeasurePrefactor hbar : ℂ) ≠ 0 := by
    exact_mod_cast (momentumMeasurePrefactor_pos hbar hhbar).ne'
  have hRR := tendsto_disorderStrength_mul_zeroBroadeningSameSideRadialEndpoint_disorder_zero
    .retarded v m probeEnergy hbar pMax hmetal hcutoff
  have hAA := tendsto_disorderStrength_mul_zeroBroadeningSameSideRadialEndpoint_disorder_zero
    .advanced v m probeEnergy hbar pMax hmetal hcutoff
  have haction :=
    tendsto_finiteCutoffContinuumBornDysonLongitudinalLadderActionZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hTotal := (haction.const_mul (2 * q ^ 2 * measure⁻¹)).sub
    ((hRR.add hAA).const_mul ((((2 * Real.pi : ℝ) : ℂ)) * q ^ 2))
  simp only [add_zero, mul_zero, sub_zero] at hTotal
  apply Tendsto.congr' ?_ (by simpa [q, measure] using hTotal)
  filter_upwards [self_mem_nhdsWithin] with disorderStrength hdisorder
  have hdisorderC : (disorderStrength : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hdisorder
  unfold finiteCutoffContinuumBornDysonLongitudinalRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
  simp only [Matrix.planarRotationBlock_mulVec_zero,
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary,
    weightedMomentumMeasurePrefactor]
  push_cast
  field_simp [hdisorderC, hmeasure]

end FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

namespace FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

/-- The fixed-cutoff zero-broadening ordered source-`.y` Středa momentum-integral response has a
finite one-sided weak-disorder limit. -/
theorem tendsto_orderedXY_momentumIntegral
    (e v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
          e v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((-16 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ))) := by
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  have hmeasure : (momentumMeasurePrefactor hbar : ℂ) ≠ 0 := by
    exact_mod_cast (momentumMeasurePrefactor_pos hbar hhbar).ne'
  have haction :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_y_div_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hscaled := haction.const_mul ((-2 : ℂ) * q ^ 2 * measure⁻¹)
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have htarget :
      ((-2 : ℂ) * q ^ 2 * measure⁻¹) *
          (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
            (probeEnergy ^ 2 + m ^ 2) /
            (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) =
        (((-16 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ)) := by
    dsimp [q, measure]
    unfold fullAngleMomentumMeasurePrefactor
    push_cast
    field_simp [hvelocity, hmeasure, hden]
    ring
  rw [htarget] at hscaled
  apply Tendsto.congr' ?_ hscaled
  filter_upwards [self_mem_nhdsWithin] with disorderStrength hdisorder
  have hdisorderC : (disorderStrength : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hdisorder
  unfold finiteCutoffContinuumBornDysonOrderedXYRetardedAdvancedDressedSurfaceMomentumIntegralZeroBroadeningBoundary
  simp only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary,
    inPlaneLadderAction_solved_apply_y]
  dsimp [q, measure]
  unfold weightedMomentumMeasurePrefactor
  push_cast
  field_simp [hdisorderC, hmeasure]

end FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

end

end QuantumTheory.Models.MassiveDirac
