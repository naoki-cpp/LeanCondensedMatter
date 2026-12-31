import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGenerator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Physical Gaussian-crossed current gradient identities

For the finite-cutoff retarded/advanced Born-Dyson Green functions, the common quadratic
spectral-center difference converts the two-resolvent first harmonics into a single-resolvent difference.
The integrated difference moment is then identified with the difference of the actual
radial scalar Green-generator derivatives, retaining the Fourier scale and momentum measure.

The scalar and Pauli-z channels for source-x use the sums of effective energies and masses;
source-y uses the corresponding differences with its Pauli/Fourier phase.
These are exact center-difference-weighted identities at finite broadening and cutoff.
No division by the gap, weak-disorder approximation, cutoff removal, or full matrix-current
gradient identity is asserted.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- The two Pauli components carried by the first angular harmonic of the crossed current.
The in-plane Pauli components instead use zeroth and second harmonics. -/
inductive CrossedFirstHarmonicComponent where
  | scalar
  | z

/-- Momentum-independent first-harmonic weight for either component and source direction. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  let eR := finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let eA := finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let mR := finiteCutoffContinuumBornEffectiveMass
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let mA := finiteCutoffContinuumBornEffectiveMass
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  match component with
  | .scalar =>
    if source = 0 then (v : ℂ) * (eR + eA) * factor
    else -Complex.I * ((v : ℂ) * (mA - mR) * factor)
  | .z =>
    if source = 0 then (v : ℂ) * (mR + mA) * factor
    else -Complex.I * ((v : ℂ) * (eA - eR) * factor)

/-- Select the physical scalar or Pauli-z first-harmonic kernel. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) : ℂ :=
  match component with
  | .scalar => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p
  | .z => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .z source v m probeEnergy broadening disorderStrength hbar pMax radius p

/-- Select the physical scalar or Pauli-z integrated crossed-current coefficient. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  match component with
  | .scalar => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
      source v m probeEnergy broadening disorderStrength hbar pMax radius
  | .z => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .z source v m probeEnergy broadening disorderStrength hbar pMax radius

/-- Both first-harmonic components become a single-resolvent difference after multiplication
by the physical spectral-center difference, for either source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel_gap_eq
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius p : ℝ) [NeZero hbar]
    (_hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    let dR := finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel (_hbar_ne := ⟨_hhbar⟩)
        component source v m probeEnergy broadening disorderStrength hbar pMax radius p =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
        (((p : ℂ) ^ 2) *
          polarFourierAngularKernel 1 (p * radius / hbar) *
          (dR⁻¹ - dA⁻¹)) := by
  letI : NeZero hbar := ⟨_hhbar⟩
  dsimp only
  have hgap := finiteCutoffContinuumBornDysonRACenterDifference_mul_inv_product
    v m probeEnergy broadening disorderStrength hbar pMax p
    hbroadening hdisorder hpMax
  have hinv (s : SpectralSide) := diracGreenReciprocal_of_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero s v m p 0 probeEnergy broadening
      disorderStrength hbar pMax hbroadening hdisorder hpMax)
  cases component
  case' scalar =>
    simp only [finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight,
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel]
  case' z =>
    simp only [finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight,
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel]
  all_goals
    simp only [finiteCutoffContinuumBornDysonRadialPauliData,
      finiteCutoffContinuumBornDysonScalarCoefficient,
      finiteCutoffContinuumBornDysonPauliCoefficient, hinv,
      InternalSpace.pauliAxisComponent]
    by_cases hs : source = 0
    · simp only [ite_eq_left hs]
      rw [← hgap]
      push_cast
      ring
    · simp only [ite_eq_right hs]
      rw [← hgap]
      push_cast
      ring

private theorem continuous_firstHarmonicRadialWeight (radius hbar : ℝ) [NeZero hbar] :
    Continuous (fun p : ℝ => (p : ℂ) ^ 2 * polarFourierAngularKernel 1 (p * radius / hbar)) :=
  (Complex.continuous_ofReal.pow 2).mul
    ((continuous_polarFourierAngularKernel 1).comp
      ((continuous_id.mul continuous_const).div continuous_const fun _ => NeZero.ne hbar))

/-- The physical RA first-harmonic *difference moment*, with exactly
one radial physical momentum measure. It is the derivative kernel of
the R/A scalar Fourier-generator difference (before the explicit
derivative identification), not an independent reference Bessel model. -/
noncomputable def finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (_hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) : ℂ :=
  have hc (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hi := ((continuous_firstHarmonicRadialWeight radius hbar).fun_mul
    ((hc .retarded).fun_sub (hc .advanced))).intervalIntegrable (μ := MeasureTheory.volume) 0 pMax
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      ((p : ℂ) ^ 2) *
        polarFourierAngularKernel 1 (p * radius / hbar) *
        ((finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
         (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)

/-- Each integrated first harmonic is its weight times the physical R/A difference moment. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent_gap_eq
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent (_hbar_ne := ⟨hhbar⟩)
        component source v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax := by
  letI : NeZero hbar := ⟨hhbar⟩
  have _hkernel : Continuous (fun q : ℝ =>
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel
        component source v m probeEnergy broadening disorderStrength hbar pMax radius q) := by
    cases component with
    | scalar =>
      exact continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
        source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    | z =>
      exact continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .z source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hIntegral :
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent
        component source v m probeEnergy broadening disorderStrength hbar pMax radius =
        (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
          ∫ p in (0 : ℝ)..pMax,
            finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel
              component source v m probeEnergy broadening disorderStrength hbar pMax radius p := by
    cases component with
    | scalar =>
      exact finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient_eq_radialKernel_integral
        source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    | z =>
      exact finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
        .z source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [hIntegral]
  unfold finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
  rw [← mul_assoc,
    mul_comm (finiteCutoffContinuumBornDysonRACenterDifference
      v m probeEnergy broadening disorderStrength hbar pMax), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  simp_rw [finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel_gap_eq
    component source v m probeEnergy broadening disorderStrength hbar pMax radius _
    hhbar hbroadening hdisorder hpMax]
  rw [intervalIntegral.integral_const_mul]
  ring

open MeasureTheory
open scoped Interval

private theorem continuous_firstHarmonicDerivativeKernel
    (side : SpectralSide) (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    [NeZero hbar] (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : ℝ => (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
      (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * radius / hbar))) := by
  have hr := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hu : Continuous (fun p : ℝ => Complex.I * (((p / hbar : ℝ) : ℂ)) *
      polarFourierAngularKernel 1 (p * radius / hbar)) := by
    have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 1 (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel 1).comp (by fun_prop)
    fun_prop
  exact (Complex.continuous_ofReal.fun_mul hr).fun_mul hu

/-- One causal Green-generator derivative equals its first-harmonic
moment after restoring the radial Fourier scale. This is a finite-cutoff
theorem and does not exchange a derivative with an improper integral. -/
private theorem finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    (hbar : ℂ) *
      deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        (_hbar_ne := ⟨hhbar⟩) side v m probeEnergy broadening disorderStrength hbar pMax r) radius =
      Complex.I * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          ((p : ℂ) ^ 2) *
            polarFourierAngularKernel 1 (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  letI : NeZero hbar := ⟨hhbar⟩
  have hr := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hm := (continuous_firstHarmonicRadialWeight radius hbar).fun_mul hr
  have _hd := continuous_firstHarmonicDerivativeKernel side v m probeEnergy broadening
    disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hderiv :=
    (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).deriv
  have hpoint (p : ℝ) :
      (hbar : ℂ) *
        (((p : ℂ) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) *
          (Complex.I * (((p / hbar : ℝ) : ℂ)) *
            polarFourierAngularKernel 1 (p * radius / hbar))) =
      Complex.I * (((p : ℂ) ^ 2) *
        polarFourierAngularKernel 1 (p * radius / hbar) *
        (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) := by
    have hden := finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hhbar, hden]
  rw [hderiv, ← mul_assoc, mul_comm (hbar : ℂ), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The exact, physically normalized R/A first-harmonic difference is
the radial derivative of the **actual** retarded-minus-advanced scalar
Born-Dyson Green generators. The imaginary Fourier phase and hbar are
not discarded or absorbed into a new definition. -/
theorem finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
      v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax =
      (hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          (_hbar_ne := ⟨hhbar⟩)
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          (_hbar_ne := ⟨hhbar⟩)
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius) := by
  letI : NeZero hbar := ⟨hhbar⟩
  let moment : SpectralSide → ℝ → ℂ := fun side p =>
    ((p : ℂ) ^ 2) *
      polarFourierAngularKernel 1 (p * radius / hbar) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
  have _hd (side : SpectralSide) := continuous_firstHarmonicDerivativeKernel side v m probeEnergy
    broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have _hderiv (side : SpectralSide) :=
    (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).differentiableAt
  have _hcont (side : SpectralSide) : Continuous (moment side) :=
    (continuous_firstHarmonicRadialWeight radius hbar).mul
      (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial side v m probeEnergy
        broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)
  have hmoment :
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ((∫ p in (0 : ℝ)..pMax, moment .retarded p) -
         (∫ p in (0 : ℝ)..pMax, moment .advanced p)) := by
    exact congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
      (finiteCutoffContinuumBornDyson_integral_radial_weight_mul_inv_sub
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
      (fun p : ℝ => (p : ℂ) ^ 2 * polarFourierAngularKernel 1 (p * radius / hbar))
      (continuous_firstHarmonicRadialWeight radius hbar))
  have hR :=
    finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
      .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
      hhbar hbroadening hdisorder hpMax
  have hA :=
    finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
      .advanced v m probeEnergy broadening disorderStrength hbar pMax radius
      hhbar hbroadening hdisorder hpMax
  rw [hmoment, mul_sub (hbar : ℂ), hR, hA]
  dsimp [moment]
  ring

/-- Exact center-difference-weighted gradient identity for both first-harmonic components
and both source directions, without dividing by the gap. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent_gap_gradient
    (component : CrossedFirstHarmonicComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * (finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent (_hbar_ne := ⟨hhbar⟩)
        component source v m probeEnergy broadening disorderStrength hbar pMax radius) =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
      ((hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          (_hbar_ne := ⟨hhbar⟩)
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          (_hbar_ne := ⟨hhbar⟩)
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius)) := by
  letI : NeZero hbar := ⟨hhbar⟩
  have _hd (side : SpectralSide) := continuous_firstHarmonicDerivativeKernel side v m probeEnergy
    broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have _hderiv (side : SpectralSide) :=
    (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).differentiableAt
  rw [finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent_gap_eq
    component source v m probeEnergy broadening disorderStrength hbar pMax radius
    hhbar hbroadening hdisorder hpMax]
  rw [← finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax]
  ring

end

end QuantumTheory.Models.MassiveDirac
