import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Transverse weak-disorder limit after current-rung regulator removal

The raw transverse component of the fixed-cutoff zero-broadening source-`x` Born-Dyson current rung
vanishes as `W → 0⁺`. The ordered Hall response consumes the first nonvanishing coefficient instead,
so this module keeps the quotient by the positive disorder strength before taking that limit.

The proof reuses the already-established full rung-vector weak-disorder limit and the fact that the
longitudinal and transverse integrated rung entries share the same radial kernel. No conductivity,
ultraviolet, thermodynamic, or simultaneous broadening/disorder limit is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

private theorem currentRungBoundary_yx_mul_xxNumerator_eq_xx_mul_yxNumerator
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0) :
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax 1 *
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
        0 0 v m probeEnergy disorderStrength hbar pMax =
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax 0 *
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
        1 0 v m probeEnergy disorderStrength hbar pMax := by
  have _hweight := (continuousOn_bornDysonBoundaryRadialWeight v m probeEnergy disorderStrength hbar
    pMax hden).intervalIntegrable (μ := volume)
  simp only [finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary,
    fun i => finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary_eq_angularNumerator_mul_integral
      i 0 v m probeEnergy disorderStrength hbar pMax hden]
  ring

/-- At fixed cutoff beyond the metallic shell, the transverse zero-broadening current-rung
coefficient divided by `W` has a finite one-sided weak-disorder limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax 1 /
          (disorderStrength : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          (v ^ 2 * (probeEnergy ^ 2 + m ^ 2)) : ℝ) : ℂ))) := by
  letI : NeZero v := ⟨hvelocity⟩
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let x := fun disorderStrength : ℝ =>
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
      0 0 v m probeEnergy disorderStrength hbar pMax
  let rx := fun disorderStrength : ℝ =>
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax 0
  let ry := fun disorderStrength : ℝ =>
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax 1
  let c : ℂ := (((2 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
    v ^ 2 : ℝ) : ℂ))
  have hl : l ≤ nhds 0 := by
    dsimp [l, nhdsWithin]
    exact inf_le_left
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by
    rw [← sq_abs m]
    nlinarith [abs_nonneg m]
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hvC : (v : ℂ) ≠ 0 := by
    exact_mod_cast hvelocity
  have hgapC : (probeEnergy : ℂ) ^ 2 - (m : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ne_of_gt hgap
  have hsumC : (probeEnergy : ℂ) ^ 2 + (m : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ne_of_gt hsum
  have hquarticC : (probeEnergy : ℂ) ^ 4 - (m : ℂ) ^ 4 ≠ 0 := by
    rw [show (probeEnergy : ℂ) ^ 4 - (m : ℂ) ^ 4 =
      ((probeEnergy : ℂ) ^ 2 - (m : ℂ) ^ 2) *
        ((probeEnergy : ℂ) ^ 2 + (m : ℂ) ^ 2) by ring]
    exact mul_ne_zero hgapC hsumC
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  have hrx : Tendsto rx l
      (nhds (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ)) := by
    simpa [rx, l, Matrix.cons_val_zero, Matrix.cons_val_one] using tendsto_pi_nhds.mp hrung 0
  have hx : Tendsto x l (nhds (((probeEnergy ^ 2 - m ^ 2 : ℝ) : ℂ))) := by
    have hcont : ContinuousAt x 0 := by
      dsimp [x]
      unfold finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
      simp only [Matrix.planarRotationBlock_apply_zero_zero, InternalSpace.pauliSandwichInPlaneCoefficients]
      unfold finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
        finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [x, finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients]
    ring
  have hx0 : (((probeEnergy ^ 2 - m ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast ne_of_gt hgap
  have hxNe : ∀ᶠ disorderStrength : ℝ in l, x disorderStrength ≠ 0 :=
    hx.eventually_ne hx0
  have hclosed := (hrx.mul (hx.inv₀ hx0)).const_mul c
  have htarget :
      c *
          ((continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
              m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ) * (((probeEnergy ^ 2 - m ^ 2 : ℝ) : ℂ))⁻¹) =
        (((Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          (v ^ 2 * (probeEnergy ^ 2 + m ^ 2)) : ℝ) : ℂ)) := by
    dsimp [c]
    unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    push_cast
    field_simp [hvC, hgapC, hsumC, hquarticC]
  rw [htarget] at hclosed
  apply Tendsto.congr' ?_ hclosed
  have hren := tendsto_finiteCutoffContinuumBornBoundaryRealRenormalization_disorder_zero v m probeEnergy hbar pMax
  filter_upwards [self_mem_nhdsWithin, hxNe, hren.eventually (Iio_mem_nhds zero_lt_one)]
    with disorderStrength hdisorder hxNonzero hrenorm
  have hdisorderC : (disorderStrength : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hdisorder
  have hcross :=
    currentRungBoundary_yx_mul_xxNumerator_eq_xx_mul_yxNumerator
      v m probeEnergy disorderStrength hbar pMax (fun p _ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary_ne_zero
          v m p probeEnergy disorderStrength hbar pMax hvelocity hhbar
          hdisorder hmetal hcutoff hrenorm)
  have hy := finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary_yx_eq_disorder_mul
    v m probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff
  rw [hy] at hcross
  have hcross' :
      ry disorderStrength * x disorderStrength =
        rx disorderStrength * ((disorderStrength : ℂ) * c) := by
    simpa [rx, ry, x, c] using hcross
  symm
  calc
    ry disorderStrength / (disorderStrength : ℂ) =
        (ry disorderStrength * x disorderStrength) /
          ((disorderStrength : ℂ) * x disorderStrength) := by
      field_simp [hdisorderC, hxNonzero]
    _ = (rx disorderStrength * ((disorderStrength : ℂ) * c)) /
          ((disorderStrength : ℂ) * x disorderStrength) := by
      rw [hcross']
    _ = c * (rx disorderStrength * (x disorderStrength)⁻¹) := by
      field_simp [hdisorderC, hxNonzero]

end

end QuantumTheory.Models.MassiveDirac
