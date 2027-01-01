import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.LongitudinalSameSide
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.ZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.HallZeroBroadeningProvenance
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limits of the zero-broadening Středa momentum integrals

After taking the fixed-disorder zero-broadening boundary, the scaled longitudinal response
and the ordered transverse response have finite one-sided weak-disorder limits. The former
uses the longitudinal ladder action and same-side endpoint limit; the latter sums the
two ordered ladder contributions. The cutoff remains fixed beyond the
metallic shell, and conductivity normalization remains downstream.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

namespace FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

/-- After the fixed-cutoff zero-broadening boundary is formed, multiplying the longitudinal Středa
momentum integral by the disorder strength gives a finite weak-disorder limit. -/
theorem tendsto_disorder_mul_momentum_integral
    (e v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) =>
        (W.1 : ℂ) *
          (momentumBoundary e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne').1)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        (2 * ((((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))) ^ 2 *
          (((momentumMeasurePrefactor hbar : ℝ) : ℂ))⁻¹ *
          (((probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ))) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  have hmeasure : (momentumMeasurePrefactor hbar : ℂ) ≠ 0 := by
    exact_mod_cast (momentumMeasurePrefactor_pos hbar).ne'
  have hval : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) :=
    Filter.tendsto_comap
  have same (side : SpectralSide) := tendsto_disorder_mul_sameSideBoundary
    side v m probeEnergy hbar pMax hcutoff
  have haction :=
    tendsto_finiteCutoffContinuumBornDysonLongitudinalLadderActionZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff
  have hTotal := (haction.const_mul (2 * q ^ 2 * measure⁻¹)).sub
    (((same .retarded).add (same .advanced)).const_mul ((((2 * Real.pi : ℝ) : ℂ)) * q ^ 2))
  simp only [add_zero, mul_zero, sub_zero] at hTotal
  apply Tendsto.congr' ?_ (by simpa [q, measure] using hTotal.comp hval)
  refine Eventually.of_forall fun W => ?_
  have hdisorderC : (W.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < W.1 from W.2).ne'
  unfold momentumBoundary
  simp only [Function.comp_apply, Matrix.planarRotationBlock_mulVec_zero,
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary,
    weightedMomentumMeasurePrefactor]
  push_cast
  field_simp [hdisorderC, hmeasure]

end FiniteCutoffBornDyson.Longitudinal.ZeroBroadeningWeakDisorder

namespace FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

/-- The fixed-cutoff zero-broadening ordered source-`.y` Středa momentum-integral response has a
finite one-sided weak-disorder limit. -/
theorem tendsto_orderedXY_momentumIntegral
    (e v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) =>
        (momentumBoundary e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne').2)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        (((-16 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ))) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  have terms := tendsto_pi_nhds.mp
    (tendsto_hallMomentumTerms e v m probeEnergy hbar pMax hmetal hcutoff)
  have total := (terms 0).add (terms 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at total
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have htarget :
      ((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m /
        (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ) +
      ((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ) =
        (((-16 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_add]
    congr 1
    field_simp [hden]
    ring
  rw [htarget] at total
  simp_rw [momentumBoundary_snd_eq_rungSolvedProvenance]
  exact total

end FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder

end

end QuantumTheory.Models.MassiveDirac
