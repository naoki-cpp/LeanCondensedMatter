import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.WeakDisorder
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryTransverseWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limits after ladder regulator removal

At fixed cutoff beyond the metallic shell, the longitudinal solved vector converges to its
dressed-current factor, while the transverse component divided by disorder strength retains
its first nonvanishing coefficient. Both limits use the same nonzero target ladder determinant.
No conductivity normalization or simultaneous regulator/disorder limit is taken here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open Filter

private theorem weakDisorderTargetOneMinusRung_ne_zero
    (m probeEnergy : ℝ) (hmetal : |m| < probeEnergy) :
    1 - (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy : ℂ) ≠ 0 := by
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by positivity
  have hden : 0 < probeEnergy ^ 2 + 3 * m ^ 2 := by positivity
  have hreal :
      1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
          m probeEnergy ≠ 0 := by
    rw [one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy (ne_of_gt hsum)]
    exact div_ne_zero (ne_of_gt hden)
      (mul_ne_zero (by norm_num) (ne_of_gt hsum))
  simpa using Complex.ofReal_ne_zero.mpr hreal

private theorem weakDisorderTargetLadderDeterminant_ne_zero
    (m probeEnergy : ℝ) (hmetal : |m| < probeEnergy) :
    inPlaneLadderDeterminant
        (inPlaneCoefficientVector
          (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy : ℂ) 0) ≠ 0 := by
  simpa [inPlaneLadderDeterminant, inPlaneCoefficientVector] using
    pow_ne_zero 2 (weakDisorderTargetOneMinusRung_ne_zero m probeEnergy hmetal)

/-- The canonical zero-broadening ladder determinant is nonzero for all sufficiently small positive
disorder strengths. -/
theorem eventually_finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary_ne_zero_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    ∀ᶠ disorderStrength : ℝ in nhdsWithin 0 (Set.Ioi 0),
      finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax ≠ 0 := by
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hdet := tendsto_inPlaneLadderDeterminant hrung
  simpa [finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary] using
    hdet.eventually_ne (weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal)

/-- At fixed cutoff beyond the metallic shell, the canonical zero-broadening solved ladder vector
converges to the longitudinal dressed-current factor
`2 (ε² + m²) / (ε² + 3 m²)` with vanishing raw transverse component. This is the repository-oriented
weak-disorder realization of the diagonal factor `F` in Ado et al., EPL 111, 37004 (2015), Eq. (11).
-/
theorem tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (inPlaneCoefficientVector
          (((2 * (probeEnergy ^ 2 + m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) 0)) := by
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m probeEnergy
  let targetRung := inPlaneCoefficientVector κ 0
  have hdet := weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal
  have hsolved :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (inPlaneLadderSolvedVector targetRung)) := by
    simpa [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary,
      targetRung, κ] using tendsto_inPlaneLadderSolvedVector hrung hdet
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  have hκ : 1 - κ ≠ 0 := by
    simpa [κ] using weakDisorderTargetOneMinusRung_ne_zero m probeEnergy hmetal
  have hfactorReal :=
    inv_one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy hden
  have hfactor :
      (1 - κ)⁻¹ =
        (((2 * (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) := by
    have hcast := congrArg Complex.ofReal hfactorReal
    push_cast at hcast
    simpa [κ] using hcast
  have htarget :
      inPlaneLadderSolvedVector targetRung =
        inPlaneCoefficientVector
          (((2 * (probeEnergy ^ 2 + m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) 0 := by
    simpa only [targetRung, inPlaneLadderSolvedVector_zero_transverse κ hκ, hfactor]
  simpa only [htarget] using hsolved

/-- The longitudinal action of the canonical zero-broadening solved ladder has the explicit
weak-disorder coefficient needed by the downstream scaled Středa conductivity limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonLongitudinalLadderActionZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        inPlaneLadderAction
          (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax)
          (finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax) 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((probeEnergy ^ 2 - m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) := by
  have hsolved :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  have htarget :
      (((2 * (probeEnergy ^ 2 + m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) - 1 =
        (((probeEnergy ^ 2 - m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast (show
      2 * (probeEnergy ^ 2 + m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) - 1 =
        (probeEnergy ^ 2 - m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) by
      field_simp [hden]
      ring)
  have hlimit := (tendsto_pi_nhds.mp hsolved 0).sub_const (1 : ℂ)
  simp only [inPlaneCoefficientVector, Matrix.cons_val_zero, htarget] at hlimit
  apply Tendsto.congr' ?_ hlimit
  filter_upwards
    [eventually_finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary_ne_zero_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff] with disorderStrength hdet
  have hfixed := congrArg (fun coefficients : InPlaneCoefficientVector => coefficients 0)
    (inPlaneLadderSolvedVector_fixedPoint
      (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax) hdet)
  simp only [Pi.add_apply, inPlaneLadderBareXSource,
    inPlaneCoefficientVector, Matrix.cons_val_zero] at hfixed
  apply sub_eq_iff_eq_add.mpr
  simpa only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary,
    add_comm] using hfixed

/-- At fixed cutoff beyond the metallic shell, the transverse action of the zero-broadening solved
ladder divided by `W` has a finite one-sided weak-disorder limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonTransverseLadderActionZeroBroadeningBoundary_div_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        inPlaneLadderAction
            (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
              v m probeEnergy disorderStrength hbar pMax)
            (finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
              v m probeEnergy disorderStrength hbar pMax) 1 /
          (disorderStrength : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ))) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let rung := fun disorderStrength : ℝ =>
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax
  let κ : ℝ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m probeEnergy
  let targetRung : InPlaneCoefficientVector := inPlaneCoefficientVector (κ : ℂ) 0
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hden : 0 < probeEnergy ^ 2 + 3 * m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hrung : Tendsto rung l (nhds targetRung) := by
    simpa [rung, l, targetRung, κ] using
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
        v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hOneMinus :
      1 - κ = (probeEnergy ^ 2 + 3 * m ^ 2) /
        (2 * (probeEnergy ^ 2 + m ^ 2)) := by
    simpa only [κ] using
      one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy (ne_of_gt hsum)
  have hdet0 : inPlaneLadderDeterminant targetRung ≠ 0 := by
    simpa only [targetRung, κ] using
      weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal
  have hdet := tendsto_inPlaneLadderDeterminant hrung
  have hslope :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hclosed := hslope.mul (hdet.inv₀ hdet0)
  have hdetEq :
      inPlaneLadderDeterminant targetRung =
        (((((probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * (probeEnergy ^ 2 + m ^ 2))) ^ 2 : ℝ) : ℂ)) := by
    simpa [targetRung, inPlaneLadderDeterminant, inPlaneCoefficientVector] using
      congrArg (fun x : ℝ => ((x : ℂ) ^ 2)) hOneMinus
  have htarget :
      (((Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          (v ^ 2 * (probeEnergy ^ 2 + m ^ 2)) : ℝ) : ℂ)) *
          (inPlaneLadderDeterminant targetRung)⁻¹ =
        (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
    rw [hdetEq]
    exact_mod_cast (show
      (Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          (v ^ 2 * (probeEnergy ^ 2 + m ^ 2))) *
          (((probeEnergy ^ 2 + 3 * m ^ 2) /
            (2 * (probeEnergy ^ 2 + m ^ 2))) ^ 2)⁻¹ =
        4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) by
      field_simp [hvelocity, ne_of_gt hsum, ne_of_gt hden]
      ring)
  rw [htarget] at hclosed
  apply Tendsto.congr' ?_ hclosed
  filter_upwards with disorderStrength
  simp only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary]
  rw [inPlaneLadderAction_apply_y]
  simp only [inPlaneLadderSolvedVector_apply_x, inPlaneLadderSolvedVector_apply_y]
  dsimp [rung]
  field_simp
  ring

/-- The transverse component of the zero-broadening dressed-current vector carries the same first
nonvanishing weak-disorder coefficient as the transverse ladder action. In the repository
`Gᴿ Γ Gᴬ` orientation, this is the scaled transverse coefficient entering the dressed-current
structure compared with Ado et al., EPL 111, 37004 (2015), Eq. (11). The retarded/advanced-order
sign and disorder-normalization conversion to Ado's `F² B` convention remain downstream. -/
theorem tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_y_div_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax 1 /
          (disorderStrength : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ))) := by
  have haction :=
    tendsto_finiteCutoffContinuumBornDysonTransverseLadderActionZeroBroadeningBoundary_div_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  apply Tendsto.congr' ?_ haction
  filter_upwards with disorderStrength
  simp only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary]
  rw [inPlaneLadderAction_apply_y]
  simp only [inPlaneLadderSolvedVector_apply_x, inPlaneLadderSolvedVector_apply_y]
  ring

end

end QuantumTheory.Models.MassiveDirac
