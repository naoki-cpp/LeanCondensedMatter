import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Damping
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.Rung
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limit after current-rung regulator removal

The canonical fixed-cutoff zero-broadening source-`x` rung is reduced privately to the shared
quadratic Lorentzian and then sent through the separate one-sided `W → 0⁺` limit. The longitudinal
rung also normalizes the positive finite-width shell mass. There is no cutoff removal or simultaneous
broadening/disorder limit.
-/

namespace QuantumTheory.Models.MassiveDirac

open scoped NNReal

noncomputable section

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

private def boundaryRACenter
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℝ :=
  (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    .retarded v m 0 probeEnergy disorderStrength hbar pMax).re

private def boundaryRAWidth
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar] : ℝ :=
  2 * continuumBornDampingScale v disorderStrength hbar *
    (probeEnergy ^ 2 + m ^ 2 -
      finiteCutoffContinuumBornBoundaryRealRenormalization
        v m probeEnergy disorderStrength hbar pMax * (probeEnergy ^ 2 - m ^ 2))

private theorem boundaryRetardedDenominator_im_eq_width
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .retarded v m 0 probeEnergy disorderStrength hbar pMax).im =
      boundaryRAWidth v m probeEnergy disorderStrength hbar pMax := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
  unfold finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
    finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary boundaryRAWidth
    finiteCutoffContinuumBornBoundaryRealRenormalization
  simp only [pow_two, Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add, finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im
      .retarded v m probeEnergy pMax hmetal hcutoff,
    SpectralSide.sign_retarded]
  rw [continuumBornDampingScale_eq_selfEnergyPrefactor
    v disorderStrength hbar]
  ring

private theorem boundaryRAProduct_eq
    (v m p probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax =
      (((boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2 : ℝ) : ℂ) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
  let D0 := finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    .retarded v m 0 probeEnergy disorderStrength hbar pMax
  let D := finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    .retarded v m p probeEnergy disorderStrength hbar pMax
  have hradial : D = D0 - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) := by
    dsimp [D, D0]
    unfold finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    push_cast
    ring
  have hstar : star D = finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .advanced v m p probeEnergy disorderStrength hbar pMax := by
    dsimp [D]
    simpa [SpectralSide.opposite] using
      (star_finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        .retarded v m p probeEnergy disorderStrength hbar pMax)
  unfold finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
  change D * _ = _
  rw [← hstar]
  rw [show D * star D = (Complex.normSq D : ℂ) by simpa using Complex.mul_conj D,
    hradial, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, D0, boundaryRetardedDenominator_im_eq_width
      v m probeEnergy disorderStrength hbar pMax hmetal hcutoff]
  dsimp [boundaryRACenter]
  push_cast
  ring

private theorem currentRungBoundary_eq_lorentzianIntegral
    (output : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hw : 0 < @boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩ _) :
    letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
        output 0 v m probeEnergy disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          output 0 v m probeEnergy disorderStrength hbar pMax *
        (((2 * Real.pi * weightedMomentumMeasurePrefactor disorderStrength hbar) *
          (∫ p in (0 : ℝ)..pMax,
            p / ((boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
              boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2)) : ℝ) : ℂ) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
  have hden : ∀ p ∈ [[(0 : ℝ), pMax]],
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax ≠ 0 := by
    intro p _
    rw [boundaryRAProduct_eq v m p probeEnergy disorderStrength hbar pMax hmetal hcutoff]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_nonneg_of_pos
      (sq_nonneg _) (sq_pos_of_pos hw)))
  have _hweight := (continuousOn_bornDysonBoundaryRadialWeight v m probeEnergy disorderStrength hbar
    pMax hden).intervalIntegrable (μ := volume)
  have _hD (p : ℝ) :
      (boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)).ne'
  have _hc : Continuous (fun p : ℝ =>
      p / ((boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2)) := by
    have hD : Continuous (fun p : ℝ =>
        (boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2) := by fun_prop
    exact Continuous.div (f := fun p : ℝ => p) (g := fun p : ℝ =>
      (boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2) continuous_id hD
      _hD
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary_eq_angularNumerator_mul_integral
    output 0 v m probeEnergy disorderStrength hbar pMax hden]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro p hp
  have _hn := hden p hp
  have _hcD := Complex.ofReal_ne_zero.mpr (_hD p)
  simp only [boundaryRAProduct_eq v m p probeEnergy disorderStrength hbar pMax hmetal hcutoff,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  ac_rfl

/-- The physical retarded Born-Dyson spectral shell has a **positive**
imaginary width approaching zero from above, and a real center converging
inside the finite-cutoff metallic interval, after taking the external
broadening boundary at fixed disorder strength.

This exposes the model-specific hypotheses needed to apply an on-shell
Lorentzian approximate identity to the *physical* crossed K2 current.
It is a sequential weak-disorder statement; no simultaneous η/W or
UV cutoff limit is claimed. -/
theorem tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let D0 := fun W : ℝ =>
      finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        .retarded v m 0 probeEnergy W hbar pMax
    Tendsto (fun W => (D0 W).re) l
      (nhds (probeEnergy ^ 2 - m ^ 2)) ∧
    Tendsto (fun W => (D0 W).im) l
      (nhdsWithin 0 (Set.Ioi 0)) ∧
    ∀ᶠ W in l, 0 < (D0 W).re ∧ (D0 W).re < v ^ 2 * pMax ^ 2 := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  dsimp only
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let Q := fun disorderStrength : ℝ =>
    probeEnergy ^ 2 + m ^ 2 -
      finiteCutoffContinuumBornBoundaryRealRenormalization
        v m probeEnergy disorderStrength hbar pMax * (probeEnergy ^ 2 - m ^ 2)
  let center := fun disorderStrength : ℝ =>
    boundaryRACenter v m probeEnergy disorderStrength hbar pMax
  let width := fun disorderStrength : ℝ =>
    boundaryRAWidth v m probeEnergy disorderStrength hbar pMax
  have hl : l ≤ nhds 0 := inf_le_left
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by
    rw [← sq_abs m]
    nlinarith [abs_nonneg m]
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hQ : Tendsto Q l (nhds (probeEnergy ^ 2 + m ^ 2)) := by
    have hcont : ContinuousAt Q 0 := by
      dsimp [Q]
      unfold finiteCutoffContinuumBornBoundaryRealRenormalization
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [Q, finiteCutoffContinuumBornBoundaryRealRenormalization]
  have hwidth0 : Tendsto width l (nhds 0) := by
    have hcont : ContinuousAt width 0 := by
      dsimp [width]
      unfold boundaryRAWidth finiteCutoffContinuumBornBoundaryRealRenormalization
        continuumBornDampingScale
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [width, boundaryRAWidth, finiteCutoffContinuumBornBoundaryRealRenormalization,
      continuumBornDampingScale]
  have hwidthPos : ∀ᶠ disorderStrength : ℝ in l, 0 < width disorderStrength := by
    filter_upwards [self_mem_nhdsWithin,
      hQ.eventually (Ioi_mem_nhds hsum)] with disorderStrength hdisorder hQPos
    have hgammaPos : 0 < continuumBornDampingScale v disorderStrength hbar := by
      unfold continuumBornDampingScale
      exact div_pos hdisorder
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (NeZero.ne hbar)))
          (sq_pos_of_ne_zero hvelocity))
    simpa [width, Q, boundaryRAWidth] using
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hgammaPos) hQPos
  have hwidth : Tendsto width l (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hwidth0, hwidthPos⟩
  have hcenter0 : Tendsto center l (nhds (probeEnergy ^ 2 - m ^ 2)) := by
    have hcont : ContinuousAt center 0 := by
      dsimp [center]
      unfold boundaryRACenter finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
        finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [center, boundaryRACenter,
      finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary,
      pow_two, Complex.mul_re]
  refine ⟨hcenter0, ?_, hcenter0.eventually (Ioo_mem_nhds hgap hcutoff)⟩
  simpa only [fun W => boundaryRetardedDenominator_im_eq_width
      v m probeEnergy W hbar pMax hmetal hcutoff]
    using hwidth

/-- At fixed cutoff beyond the metallic shell, the canonical zero-broadening source-`x` rung tends
as one in-plane vector to `(κ, 0)`. -/
theorem tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength =>
        finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        ((![(continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ), 0] : Fin 2 → ℂ))) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let Q := fun disorderStrength : ℝ =>
    probeEnergy ^ 2 + m ^ 2 -
      finiteCutoffContinuumBornBoundaryRealRenormalization
        v m probeEnergy disorderStrength hbar pMax * (probeEnergy ^ 2 - m ^ 2)
  let center := fun disorderStrength : ℝ =>
    boundaryRACenter v m probeEnergy disorderStrength hbar pMax
  let width := fun disorderStrength : ℝ =>
    boundaryRAWidth v m probeEnergy disorderStrength hbar pMax
  let scale := fun disorderStrength : ℝ =>
    2 * Real.pi * weightedMomentumMeasurePrefactor disorderStrength hbar
  have hl : l ≤ nhds 0 := inf_le_left
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by
    rw [← sq_abs m]
    nlinarith [abs_nonneg m]
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hQ : Tendsto Q l (nhds (probeEnergy ^ 2 + m ^ 2)) := by
    have hcont : ContinuousAt Q 0 := by
      dsimp [Q]
      unfold finiteCutoffContinuumBornBoundaryRealRenormalization
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [Q, finiteCutoffContinuumBornBoundaryRealRenormalization]
  have hshell := tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
    v m probeEnergy hbar pMax hmetal hcutoff
  dsimp only at hshell
  have hwidth : Tendsto width l (nhdsWithin 0 (Set.Ioi 0)) := by
    simpa only [fun W => boundaryRetardedDenominator_im_eq_width
      v m probeEnergy W hbar pMax hmetal hcutoff]
      using hshell.2.1
  have hcenter0 : Tendsto center l (nhds (probeEnergy ^ 2 - m ^ 2)) := hshell.1
  have hdenNe : 2 * Real.pi * (probeEnergy ^ 2 + m ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt hsum)
  have hscaledQ := (tendsto_const_nhds (x := 2 * Real.pi)).mul hQ
  have _hQevent := hscaledQ.eventually_ne hdenNe
  have hscaleClosed := hscaledQ.inv₀ hdenNe
  have hwidthPos : ∀ᶠ w in l, 0 < width w := hwidth.eventually self_mem_nhdsWithin
  have _hwidthNe : ∀ᶠ w in l, 2 * v ^ 2 * width w ≠ 0 :=
    hwidthPos.mono fun _ hw => mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hvelocity)) hw.ne'
  have hscale :
      Tendsto (fun disorderStrength =>
        scale disorderStrength * (2 * v ^ 2 * width disorderStrength)⁻¹) l
        (nhds ((2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))⁻¹)) := by
    apply Tendsto.congr' ?_ hscaleClosed
    have hw : ∀ᶠ w : ℝ in l, 0 < w := self_mem_nhdsWithin
    refine ((hw.and (hQ.eventually (Ioi_mem_nhds hsum))).and _hwidthNe).mono ?_
    intro disorderStrength h
    have hdisorder := h.1.1
    have hQPos := h.1.2
    have _hne := h.2
    have hgammaNe : continuumBornDampingScale v disorderStrength hbar ≠ 0 := by
      unfold continuumBornDampingScale
      exact div_ne_zero (ne_of_gt hdisorder)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (NeZero.ne hbar)))
          (pow_ne_zero 2 hvelocity))
    have hpref := continuumBornDisorderMeasurePrefactor_eq_dampingScale
      v disorderStrength hbar
    have _hq : Q disorderStrength ≠ 0 := (show 0 < Q disorderStrength from hQPos).ne'
    dsimp [Q] at _hq
    dsimp [scale, width, Q]
    unfold boundaryRAWidth
    rw [hpref]
    field_simp [hvelocity, hgammaNe, ne_of_gt hQPos, Real.pi_ne_zero]
  have _hden : ∀ᶠ x in l, ∀ p : ℝ, (center x - v ^ 2 * p ^ 2) ^ 2 + width x ^ 2 ≠ 0 :=
    (hwidth.eventually self_mem_nhdsWithin).mono fun x hx _ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (show 0 < width x from hx))).ne'
  have hkernel := Real.tendsto_scaled_integral_radialQuadraticLorentzian_nhdsGT_zero
    v pMax hvelocity hcenter0 hgap (by linarith) hwidth hscale
  rw [tendsto_pi_nhds]
  intro output
  let n0 : ℂ := ![(probeEnergy ^ 2 - m ^ 2 : ℝ), 0] output
  -- Only the shell integral is singular. The full numerator is continuous at W = 0.
  have hnum' :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
            output 0 v m probeEnergy disorderStrength hbar pMax)
        l (nhds n0) := by
    have hc : ContinuousAt (fun W : ℝ =>
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          output 0 v m probeEnergy W hbar pMax) 0 := by
      fin_cases output <;>
        simp only [finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
          Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
          finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary] <;> fun_prop
    convert hc.tendsto.mono_left hl using 1
    fin_cases output <;>
      simp [n0, finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
        Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients,
        finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
        finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary, pow_two]
  have hclosed := hnum'.mul hkernel.ofReal
  have htarget :
      n0 * ((((2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))⁻¹ * Real.pi : ℝ) : ℂ)) =
        (![(continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ), 0] : Fin 2 → ℂ) output := by
    fin_cases output
    · dsimp [n0]
      unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      push_cast
      field_simp [Real.pi_ne_zero, ne_of_gt hsum]
    · simp [n0, Matrix.cons_val_one]
  rw [htarget] at hclosed
  apply Tendsto.congr' ?_ hclosed
  refine (hwidth.eventually self_mem_nhdsWithin).mono ?_
  intro disorderStrength hw
  have _hpos : 0 < width disorderStrength := hw
  have _hpoint (p : ℝ) :
      (center disorderStrength - v ^ 2 * p ^ 2) ^ 2 + width disorderStrength ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos _hpos)).ne'
  exact (currentRungBoundary_eq_lorentzianIntegral
      output v m probeEnergy disorderStrength hbar pMax hmetal hcutoff hw).symm

/-- The regulated retarded shell density has no poles at any radial momentum. -/
theorem continuous_finiteCutoffBornDysonShellDensity
    (v m E η W hbar P : ℝ) [NeZero hbar] (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    Continuous fun p : ℝ => p / Complex.normSq
      (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P) := by
  have hd : Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P := by
    unfold finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
    fun_prop
  exact continuous_id.div (Complex.continuous_normSq.comp hd) fun p =>
    (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E η W hbar P hη hW hP)).ne'

/-- Positive radial mass controlling a finite-cutoff Fourier Green sandwich:
one disorder line, the full angular measure, and the squared modulus of the actual
retarded denominator. For `W,P ≥ 0` and `η ≠ 0` the density on `[0,P]` is nonnegative.
Extend the regulated mass by zero outside this domain. -/
def finiteCutoffBornDysonWeightedShellMass (v m E η W hbar P : ℝ) [NeZero hbar] : ℝ :=
  if η ≠ 0 then if 0 ≤ W then if 0 ≤ P then
    (2 * Real.pi * weightedMomentumMeasurePrefactor W hbar) *
      ∫ p in (0 : ℝ)..P, p / Complex.normSq
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P)
  else 0 else 0 else 0

/-- The normalized positive shell mass is fixed by the *computed* longitudinal rung,
not an adjustable normalization or an assumed bound on a Fourier current. The
undivided identity is valid even when the real numerator vanishes. -/
theorem finiteCutoffBornDyson_longitudinalRung_eq_numerator_mul_shellMass
    (v m E η W hbar P : ℝ) [NeZero hbar] (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    finiteCutoffContinuumBornDysonCurrentRungVector v m E η W hbar P 0 =
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator 0 0 v m E η W hbar P *
        (finiteCutoffBornDysonWeightedShellMass v m E η W hbar P : ℂ) := by
  have hc := continuous_finiteCutoffBornDysonShellDensity v m E η W hbar P hη hW hP
  have _hi := hc.intervalIntegrable (μ := volume) 0 P
  have _hcomplex := (Complex.continuous_ofReal.comp hc).intervalIntegrable (μ := volume) 0 P
  have _hrung := (continuous_finiteBroadeningBornCurrentRungRadialIntegrand
    0 0 v m E η W hbar P hη hW hP).intervalIntegrable (μ := volume) 0 P
  let D := fun p : ℝ => finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P
  have hd (p : ℝ) : finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p E η W hbar P = (Complex.normSq (D p) : ℂ) := by
    have hs : star (D p) = finiteCutoffContinuumBornDysonDenominator .advanced v m p 0 E η W hbar P :=
      star_finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P hη
    rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct, ← hs]
    exact Complex.mul_conj _
  have hn (p : ℝ) : (Complex.normSq (D p) : ℂ) ≠ 0 := by
    rw [← hd]
    exact finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
      v m p E η W hbar P hη hW hP
  unfold finiteCutoffContinuumBornDysonCurrentRungVector
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_eq_integral
    0 0 v m E η W hbar P hη hW hP]
  rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hη, ite_eq_left hW, ite_eq_left hP]
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
    finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient_eq_denominatorForm
      0 0 v m p E η W hbar P (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
        v m p E η W hbar P hη hW hP), hd]
  have _hn := hn p
  dsimp [D] at _hn ⊢
  push_cast
  ring

/-- Compose the fixed-disorder limit with the weak-disorder limit in that order. -/
theorem tendsto_ordered_of_boundaries {X : Type*} [TopologicalSpace X]
    {l : Filter ℝ} {f : ℝ → ℝ → X} {b : ℝ → X} {x : X}
    (inner : ∀ᶠ W in l, Tendsto (f W) l (nhds (b W))) (outer : Tendsto b l (nhds x)) :
    Tendsto (fun q : ℝ × ℝ => f q.1 q.2) (l.curry l) (nhds x) := by
  rw [tendsto_nhds]
  intro s hs hx
  change ∀ᶠ q : ℝ × ℝ in l.curry l, f q.1 q.2 ∈ s
  rw [eventually_curry_iff]
  filter_upwards [inner, outer (hs.mem_nhds hx)] with W hW hb
  exact hW (hs.mem_nhds hb)

/-- The real part of the boundary self-energy shift vanishes with the disorder strength. -/
theorem tendsto_finiteCutoffContinuumBornBoundaryRealRenormalization_disorder_zero
    (v m E hbar P : ℝ) [NeZero hbar] :
    Tendsto (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
        v m E W hbar P) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : ContinuousAt (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
      v m E W hbar P) 0 := by
    unfold finiteCutoffContinuumBornBoundaryRealRenormalization
    fun_prop
  simpa [finiteCutoffContinuumBornBoundaryRealRenormalization] using
    h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- For sufficiently weak positive disorder, the whole current rung has
a zero-width boundary at fixed metallic cutoff. -/
theorem eventually_tendsto_bornDysonCurrentRung_boundary
    (v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ W in l, Tendsto (fun η => finiteCutoffContinuumBornDysonCurrentRungVector v m E η W ℏ P)
      l (nhds (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary v m E W ℏ P)) := by
  intro l
  have hren := tendsto_finiteCutoffContinuumBornBoundaryRealRenormalization_disorder_zero v m E ℏ P
  filter_upwards [self_mem_nhdsWithin, hren.eventually (Iio_mem_nhds zero_lt_one)] with W hW hr
  exact tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
    ⟨v, m, E, W, ℏ, P, NeZero.ne ℏ, hW, hmetal, hcut⟩ hr

/-- The longitudinal rung and the spectral coefficients which form the Dirac Fourier
numerator have concrete metallic limits in the order `η→0⁺` at fixed `W`, then `W→0⁺`.
In particular the retarded and advanced numerators become equal; this is not a hypothesis
on either dressed current. -/
theorem finiteCutoffBornDyson_ordered_fourierData
    (v m E hbar : ℝ) (P : ℝ≥0) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonCurrentRungVector
      v m E q.2 q.1 hbar P 0) (l.curry l)
      (nhds (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ)) ∧
    ∀ s, Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornEffectiveEnergy
      s v m E q.2 q.1 hbar P) (l.curry l) (nhds (E : ℂ)) ∧
      Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornEffectiveMass
        s v m E q.2 q.1 hbar P) (l.curry l) (nhds (m : ℂ)) := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  intro l
  have hl : l ≤ nhds 0 := inf_le_left
  constructor
  · let Rb W := finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary v m E W hbar P 0
    apply tendsto_ordered_of_boundaries (l := l) (b := Rb)
      (f := fun W η => finiteCutoffContinuumBornDysonCurrentRungVector v m E η W hbar P 0)
    · exact (eventually_tendsto_bornDysonCurrentRung_boundary v m E hbar P hmetal hcut).mono
        fun _ h => tendsto_pi_nhds.mp h 0
    · exact tendsto_pi_nhds.mp
        (tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
          v m E hbar P hmetal hcut) 0
  · intro s
    constructor
    · let b W := finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary s v m E W hbar P
      apply tendsto_ordered_of_boundaries (l := l) (b := b)
        (f := fun W η => finiteCutoffContinuumBornEffectiveEnergy s v m E η W hbar P)
      · exact .of_forall fun W => tendsto_finiteCutoffContinuumBornEffectiveEnergy_broadening_zero
          s v m E W hbar P hmetal hcut
      · have h : ContinuousAt b 0 := by unfold b finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary; fun_prop
        simpa [b, finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary] using h.tendsto.mono_left hl
    · let b W := finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary s v m E W hbar P
      apply tendsto_ordered_of_boundaries (l := l) (b := b)
        (f := fun W η => finiteCutoffContinuumBornEffectiveMass s v m E η W hbar P)
      · exact .of_forall fun W => tendsto_finiteCutoffContinuumBornEffectiveMass_broadening_zero
          s v m E W hbar P hmetal hcut
      · have h : ContinuousAt b 0 := by unfold b finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary; fun_prop
        simpa [b, finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary] using h.tendsto.mono_left hl

/-- The positive regulators are eventually in their defining physical ranges. -/
theorem eventually_positive_born_regulators :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
  intro l
  have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  exact (h.prod_mk h).filter_mono curry_le_prod

/-- The finite-cutoff positive shell mass has an actual finite limit as `η→0⁺`
first and then `W→0⁺`; the curried filter does **not** permit diagonal paths.
The limit is `κ/(E²−m²)` with `κ=(E²−m²)/(2(E²+m²))`, hence controls
the total variation of the normalized Fourier weight even at the moving pole. -/
theorem tendsto_finiteCutoffBornDysonWeightedShellMass_ordered
    (v m E hbar : ℝ) (P : ℝ≥0) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P)
      (l.curry l) (nhds ((2 * (E ^ 2 + m ^ 2))⁻¹)) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  let N η W := finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator 0 0 v m E η W hbar P
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
  have hE : 0 < E := (abs_nonneg m).trans_lt hmetal
  have hgap : 0 < E ^ 2 - m ^ 2 := by
    rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hsum : 0 < E ^ 2 + m ^ 2 := by positivity
  obtain ⟨hr, hd⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hmetal hcut
  have hn : Tendsto (fun q : ℝ × ℝ => N q.2 q.1) (l.curry l) (nhds ((E ^ 2 - m ^ 2 : ℝ) : ℂ)) := by
    have h := ((hd .retarded).1.mul (hd .advanced).1).sub ((hd .retarded).2.mul (hd .advanced).2)
    simpa only [N, finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumerator,
      Matrix.planarRotationBlock_apply_zero_zero, InternalSpace.pauliSandwichInPlaneCoefficients,
      Matrix.cons_val_zero, Complex.ofReal_sub, Complex.ofReal_pow, pow_two, Complex.ofReal_mul] using h
  have hg : ((E ^ 2 - m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgap.ne'
  have hη : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.2 :=
    eventually_positive_born_regulators.mono fun _ h => h.2
  have hmass : Tendsto (fun q : ℝ × ℝ => (finiteCutoffBornDysonWeightedShellMass
      v m E q.2 q.1 hbar P : ℂ)) (l.curry l) (nhds (κ / ((E ^ 2 - m ^ 2 : ℝ) : ℂ))) := by
    apply (hr.div hn hg).congr'
    have hw : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 :=
      eventually_curry_iff.mpr ((show ∀ᶠ t : ℝ in l, 0 < t from self_mem_nhdsWithin).mono
        fun _ ht => Eventually.of_forall fun _ => ht)
    filter_upwards [hη, hn.eventually_ne hg, hw] with q hηq hnq hwq
    exact (div_eq_iff hnq).mpr (by
      rw [mul_comm]; exact finiteCutoffBornDyson_longitudinalRung_eq_numerator_mul_shellMass
        v m E q.2 q.1 hbar P hηq.ne' hwq.le P.property)
  have he : κ / ((E ^ 2 - m ^ 2 : ℝ) : ℂ) = (((2 * (E ^ 2 + m ^ 2))⁻¹ : ℝ) : ℂ) := by
    have hreal : continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal) /
        (E ^ 2 - m ^ 2) = (2 * (E ^ 2 + m ^ 2))⁻¹ := by
      unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      field_simp [hgap.ne', hsum.ne']
    simpa only [κ, Complex.ofReal_div] using congrArg (fun x : ℝ => (x : ℂ)) hreal
  rw [he] at hmass
  exact Complex.continuous_re.continuousAt.tendsto.comp hmass

/-- The radial momentum dependence is a real shift of the zero-momentum pole. -/
theorem bornDyson_retarded_radial_shift (v m E hbar P : ℝ) [NeZero hbar] (q : ℝ × ℝ) (p : ℝ) :
    finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P =
      finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P -
        ((v ^ 2 * p ^ 2 : ℝ) : ℂ) := by
  simp [finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]

/-- The retarded pole stays off the radial integration path at positive width. -/
theorem eventually_retarded_shift_ne_zero (v m E hbar P : ℝ) [NeZero hbar] (hP : 0 ≤ P) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ p : ℝ,
      finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P -
        ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
  intro l
  filter_upwards [eventually_positive_born_regulators] with q hq p
  rw [← bornDyson_retarded_radial_shift]
  exact finiteCutoffContinuumBornDysonDenominator_ne_zero .retarded v m p 0 E q.2 q.1 hbar P hq.2.ne' hq.1.le hP

private theorem radial_mass_regular (v P : ℝ) (z : ℂ)
    (hne : ∀ p : ℝ, z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntervalIntegrable (fun p : ℝ => p / Complex.normSq (z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))
      volume 0 P := by
  have hc : Continuous (fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact (continuous_id.div (Complex.continuous_normSq.comp hc)
    (fun p => (Complex.normSq_pos.mpr (hne p)).ne')).intervalIntegrable _ _

/-- The squared resolvent has a finite radial integral away from real poles. -/
theorem eventually_radial_mass_regular {Q : Type*} {l : Filter Q}
    (v P : ℝ) (z : Q → ℂ) (hne : ∀ᶠ q in l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    ∀ᶠ q in l, IntervalIntegrable
      (fun p : ℝ => p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) volume 0 P :=
  hne.mono fun q hq => radial_mass_regular v P (z q) hq

/-- Removing the angular normalization from the weighted shell mass gives
the common bound for the spectral boundary and the Fourier current. -/
theorem isBoundedUnder_bornDyson_radial_shell (v m E hbar : ℝ) (P : ℝ≥0) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let z (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P
    have hne : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
      eventually_retarded_shift_ne_zero v m E hbar P P.property
    have _hn := hne.mono fun _ hq p => (Complex.normSq_pos.mpr (hq p)).ne'
    have _hi := eventually_radial_mass_regular v P z hne
    (l.curry l).IsBoundedUnder (· ≤ ·) (fun q => q.1 *
      ∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
  intro l z hneShift hnShift hiShift
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := bornDyson_retarded_radial_shift v m E hbar P q p
  let μ := fullAngleMomentumMeasurePrefactor hbar
  have hμ : 0 < μ := fullAngleMomentumMeasurePrefactor_pos hbar
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hmetal hcut
  have hmass (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) (hd : ∀ p, D q p ≠ 0)
      (_hi : IntervalIntegrable (fun p => p / Complex.normSq (D q p)) volume 0 P) :
      (finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P) / μ =
      q.1 * ∫ p in (0 : ℝ)..P, p / Complex.normSq (D q p) := by
    have _hn (p : ℝ) := (Complex.normSq_pos.mpr (hd p)).ne'
    have _hd (p : ℝ) : Complex.normSq (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 E q.2 q.1 hbar P) ≠ 0 := by rw [heq]; exact _hn p
    have _hi' : IntervalIntegrable (fun p : ℝ => p / Complex.normSq
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)) volume 0 P := by
      simpa only [heq] using _hi
    rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hq.2.ne', ite_eq_left hq.1.le, ite_eq_left (show 0 ≤ (P : ℝ) from P.property)]
    unfold weightedMomentumMeasurePrefactor
    simp_rw [heq]
    apply (div_eq_iff hμ.ne').mpr
    dsimp [μ, fullAngleMomentumMeasurePrefactor]
    ring
  have hpos := eventually_positive_born_regulators
  exact ((hm.div_const μ).congr' ((hpos.and hneShift).mono fun q hq =>
    hmass q hq.1 hq.2 (radial_mass_regular v P (z q) hq.2))).isBoundedUnder_le

end

end QuantumTheory.Models.MassiveDirac
