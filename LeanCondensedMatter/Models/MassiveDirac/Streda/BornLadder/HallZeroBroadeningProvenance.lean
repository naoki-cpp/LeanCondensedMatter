import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.ZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Provenance expansion of the zero-broadening ordered transverse Středa endpoint

The ordered `xy` zero-broadening endpoint is built from the transverse component of the canonical
in-plane ladder action. In the repository `Gᴿ Γ Gᴬ` orientation that component is exactly

```text
r_y Γ_x + r_x Γ_y
```

Here r is the integrated rung and Γ is the solved current vertex. Both terms share a prefactor. Their sum gives the ordered transverse momentum
integral before conductivity normalization. Neither term alone identifies a
scattering mechanism.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open Filter QuantumTheory.Transport

/-- The two ordered xy contributions, from r_y Γ_x and r_x Γ_y respectively. -/
def hallMomentumTerms (e v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hW : disorderStrength ≠ 0) : Fin 2 → ℂ :=
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let pref : ℂ :=
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
  have _hpref : pref ≠ 0 := weightedPrefactor_ne hW
  let solved := finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let rung := finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
    v m probeEnergy disorderStrength hbar pMax
  let scale := (-2 : ℂ) * q ^ 2 * pref⁻¹
  ![scale * (rung 1 * solved 0), scale * (rung 0 * solved 1)]

/-- Exact decomposition at nonzero disorder, before taking any limit. -/
theorem momentumBoundary_snd_eq_rungSolvedProvenance
    (e v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hW : disorderStrength ≠ 0) :
    (momentumBoundary e v m probeEnergy disorderStrength hbar pMax hW).2 =
      hallMomentumTerms e v m probeEnergy disorderStrength hbar pMax hW 0 +
      hallMomentumTerms e v m probeEnergy disorderStrength hbar pMax hW 1 := by
  simp [momentumBoundary, hallMomentumTerms, Matrix.planarRotationBlock_mulVec_one]
  ring

/-- Joint weak-disorder limit of the two ordered xy contributions. -/
theorem tendsto_hallMomentumTerms
    (e v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun W : Set.Ioi (0 : ℝ) => hallMomentumTerms e v m probeEnergy W.1 hbar pMax (show 0 < W.1 from W.2).ne')
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds
        ((![(((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)), (((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
            (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ))] : Fin 2 → ℂ))) := by
  letI : NeZero v := ⟨hvelocity⟩
  have hval : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) :=
    Filter.tendsto_comap
  unfold hallMomentumTerms
  let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  have hmeasureReal : momentumMeasurePrefactor hbar ≠ 0 :=
    (momentumMeasurePrefactor_pos hbar hhbar).ne'
  have hmeasure : measure ≠ 0 := by
    dsimp [measure]
    exact_mod_cast hmeasureReal
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · have hslope :=
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
        v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
    have hsolved :=
      tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_disorder_zero
        v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
    have hsolvedX := tendsto_pi_nhds.mp hsolved (0 : Fin 2)
    simp only [Matrix.cons_val_zero] at hsolvedX
    have hscaled := (hslope.mul hsolvedX).const_mul ((-2 : ℂ) * q ^ 2 * measure⁻¹)
    have htargetReal :
        (-2 : ℝ) * ((-e) * v) ^ 2 * (momentumMeasurePrefactor hbar)⁻¹ *
            ((Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
              (v ^ 2 * (probeEnergy ^ 2 + m ^ 2))) *
              (2 * (probeEnergy ^ 2 + m ^ 2) /
                (probeEnergy ^ 2 + 3 * m ^ 2))) =
          -8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m /
            (probeEnergy ^ 2 + 3 * m ^ 2) := by
      unfold fullAngleMomentumMeasurePrefactor
      (field_simp [hvelocity, hmeasureReal, hsum, hden]; ring)
    apply Tendsto.congr' ?_ (by
      rw [← htargetReal]
      dsimp only [q, measure] at hscaled
      apply (hscaled.comp hval).mono_right
      apply le_of_eq
      apply congrArg nhds
      push_cast
      ring)
    refine Eventually.of_forall fun W => ?_
    have hdisorderC : (W.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < W.1 from W.2).ne'
    dsimp [Function.comp_def, q, measure, weightedMomentumMeasurePrefactor]
    push_cast
    field_simp [hdisorderC, hmeasure]
  · have hrung :=
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
        v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
    have hrungX := tendsto_pi_nhds.mp hrung (0 : Fin 2)
    simp only [Matrix.cons_val_zero] at hrungX
    have hsolvedSlope :=
      tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_y_div_disorder_zero
        v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
    have hscaled := (hrungX.mul hsolvedSlope).const_mul ((-2 : ℂ) * q ^ 2 * measure⁻¹)
    have htargetReal :
        (-2 : ℝ) * ((-e) * v) ^ 2 * (momentumMeasurePrefactor hbar)⁻¹ *
            (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
                m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) *
              (4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
                (probeEnergy ^ 2 + m ^ 2) /
                (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) =
          -8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
            (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 := by
      unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        fullAngleMomentumMeasurePrefactor
      (field_simp [hvelocity, hmeasureReal, hsum, hden]; ring)
    apply Tendsto.congr' ?_ (by
      rw [← htargetReal]
      dsimp only [q, measure] at hscaled
      apply (hscaled.comp hval).mono_right
      apply le_of_eq
      apply congrArg nhds
      push_cast
      ring)
    refine Eventually.of_forall fun W => ?_
    have hdisorderC : (W.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < W.1 from W.2).ne'
    dsimp [Function.comp_def, q, measure, weightedMomentumMeasurePrefactor]
    push_cast
    field_simp [hdisorderC, hmeasure]

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
