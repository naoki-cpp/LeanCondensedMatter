import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Damping
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.Rung
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limit after current-rung regulator removal

The canonical fixed-cutoff zero-broadening source-`x` rung is reduced privately to the shared
quadratic Lorentzian and then sent through the separate one-sided `W → 0⁺` limit. No exact radial
normal-form API, cutoff limit, or simultaneous broadening/disorder limit is exposed.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

private def boundaryRACenter
    (v m probeEnergy disorderStrength hbar pMax : ℝ) : ℝ :=
  (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    .retarded v m 0 probeEnergy disorderStrength hbar pMax).re

private def boundaryRAWidth
    (v m probeEnergy disorderStrength hbar pMax : ℝ) : ℝ :=
  2 * continuumBornDampingScale v disorderStrength hbar *
    (probeEnergy ^ 2 + m ^ 2 -
      finiteCutoffContinuumBornBoundaryRealRenormalization
        v m probeEnergy disorderStrength hbar pMax * (probeEnergy ^ 2 - m ^ 2))

private theorem boundaryRetardedDenominator_im_eq_width
    (v m probeEnergy disorderStrength hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) :
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .retarded v m 0 probeEnergy disorderStrength hbar pMax).im =
      boundaryRAWidth v m probeEnergy disorderStrength hbar pMax := by
  unfold finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
    finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary boundaryRAWidth
    finiteCutoffContinuumBornBoundaryRealRenormalization
  simp only [pow_two, Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add, finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im,
    SpectralSide.sign_retarded]
  rw [continuumBornDampingScale_eq_selfEnergyPrefactor
    v disorderStrength hbar hvelocity hhbar]
  ring

private theorem boundaryRAProduct_eq
    (v m p probeEnergy disorderStrength hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProductZeroBroadeningBoundary
        v m p probeEnergy disorderStrength hbar pMax =
      (((boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
        boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2 : ℝ) : ℂ) := by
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
      v m probeEnergy disorderStrength hbar pMax hvelocity hhbar]
  dsimp [boundaryRACenter]
  push_cast
  ring

private theorem currentRungBoundary_eq_lorentzianIntegral
    (output : Fin 2)
    (v m probeEnergy disorderStrength hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) :
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary
        output 0 v m probeEnergy disorderStrength hbar pMax =
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
          output 0 v m probeEnergy disorderStrength hbar pMax *
        (((2 * Real.pi * weightedMomentumMeasurePrefactor disorderStrength hbar) *
          (∫ p in (0 : ℝ)..pMax,
            p / ((boundaryRACenter v m probeEnergy disorderStrength hbar pMax - v ^ 2 * p ^ 2) ^ 2 +
              boundaryRAWidth v m probeEnergy disorderStrength hbar pMax ^ 2)) : ℝ) : ℂ) := by
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficientZeroBroadeningBoundary_eq_angularNumerator_mul_integral]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [boundaryRAProduct_eq v m p probeEnergy disorderStrength hbar pMax hvelocity hhbar,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- The physical retarded Born-Dyson spectral shell has a **positive**
imaginary width approaching zero from above, and a real center converging
inside the finite-cutoff metallic interval, after taking the external
broadening boundary at fixed disorder strength.

This exposes the model-specific hypotheses needed to apply an on-shell
Lorentzian approximate identity to the *physical* crossed K2 current.
It is a sequential weak-disorder statement; no simultaneous η/W or
UV cutoff limit is claimed. -/
theorem tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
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
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hhbar))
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
      v m probeEnergy W hbar pMax hvelocity hhbar]
    using hwidth

/-- At fixed cutoff beyond the metallic shell, the canonical zero-broadening source-`x` rung tends
as one in-plane vector to `(κ, 0)`. -/
theorem tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength =>
        finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (inPlaneCoefficientVector
          (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy : ℂ) 0)) := by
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
    v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff
  dsimp only at hshell
  have hwidth : Tendsto width l (nhdsWithin 0 (Set.Ioi 0)) := by
    simpa only [fun W => boundaryRetardedDenominator_im_eq_width
      v m probeEnergy W hbar pMax hvelocity hhbar]
      using hshell.2.1
  have hcenter0 : Tendsto center l (nhds (probeEnergy ^ 2 - m ^ 2)) := hshell.1
  have hdenNe : 2 * Real.pi * (probeEnergy ^ 2 + m ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt hsum)
  have hscaleClosed := (tendsto_const_nhds.mul hQ).inv₀ hdenNe
  have hscale :
      Tendsto (fun disorderStrength =>
        scale disorderStrength * (2 * v ^ 2 * width disorderStrength)⁻¹) l
        (nhds ((2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))⁻¹)) := by
    apply Tendsto.congr' ?_ hscaleClosed
    filter_upwards [self_mem_nhdsWithin,
      hQ.eventually (Ioi_mem_nhds hsum)] with disorderStrength hdisorder hQPos
    have hgammaNe : continuumBornDampingScale v disorderStrength hbar ≠ 0 := by
      unfold continuumBornDampingScale
      exact div_ne_zero (ne_of_gt hdisorder)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hhbar))
          (pow_ne_zero 2 hvelocity))
    have hpref := continuumBornDisorderMeasurePrefactor_eq_dampingScale
      v disorderStrength hbar hvelocity hhbar
    dsimp [scale, width, Q]
    unfold boundaryRAWidth
    rw [hpref]
    field_simp [hvelocity, hgammaNe, ne_of_gt hQPos, Real.pi_ne_zero]
  have hkernel := Real.tendsto_scaled_integral_radialQuadraticLorentzian_nhdsGT_zero
    v pMax hvelocity hcenter0 hgap (by linarith) hwidth hscale
  rw [tendsto_pi_nhds]
  intro output
  let n0 : ℂ := ![(probeEnergy ^ 2 - m ^ 2 : ℝ), 0] output
  have hE (side : SpectralSide) :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
            side v m probeEnergy disorderStrength hbar pMax)
        l (nhds (probeEnergy : ℂ)) := by
    have hcont : ContinuousAt
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
            side v m probeEnergy disorderStrength hbar pMax) 0 := by
      unfold finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary]
  have hM (side : SpectralSide) :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
            side v m probeEnergy disorderStrength hbar pMax)
        l (nhds (m : ℂ)) := by
    have hcont : ContinuousAt
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
            side v m probeEnergy disorderStrength hbar pMax) 0 := by
      unfold finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
      fun_prop
    convert hcont.tendsto.mono_left hl using 1
    simp [finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary]
  have hX := (hE .retarded).mul (hE .advanced) |>.sub ((hM .retarded).mul (hM .advanced))
  have hY := (((hE .advanced).mul (hM .retarded)).sub
    ((hE .retarded).mul (hM .advanced))).const_mul Complex.I
  have hnum' :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary
            output 0 v m probeEnergy disorderStrength hbar pMax)
        l (nhds n0) := by
    fin_cases output
    · simpa [n0,
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
        inPlaneIsotropicMatrix, InternalSpace.pauliSandwichInPlaneCoefficients, pow_two] using hX
    · simpa [n0,
        finiteCutoffContinuumBornDysonRetardedAdvancedAngularNumeratorZeroBroadeningBoundary,
        inPlaneIsotropicMatrix, InternalSpace.pauliSandwichInPlaneCoefficients, pow_two] using hY
  have hclosed := hnum'.mul hkernel.ofReal
  have htarget :
      n0 * ((((2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))⁻¹ * Real.pi : ℝ) : ℂ)) =
        inPlaneCoefficientVector
          (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy : ℂ) 0 output := by
    fin_cases output
    · dsimp [n0]
      simp only [inPlaneCoefficientVector]
      unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      push_cast
      field_simp [Real.pi_ne_zero, ne_of_gt hsum]
    · simp [n0, inPlaneCoefficientVector]
  rw [htarget] at hclosed
  apply Tendsto.congr' ?_ hclosed
  filter_upwards with disorderStrength
  simpa [finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary,
    center, width, scale] using
    (currentRungBoundary_eq_lorentzianIntegral
      output v m probeEnergy disorderStrength hbar pMax hvelocity hhbar).symm

end

end QuantumTheory.Models.MassiveDirac
