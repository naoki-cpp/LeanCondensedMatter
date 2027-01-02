import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGreenFunction
import LeanCondensedMatter.Transport.Analysis.RadialFourier

set_option linter.style.header false

/-!
# Physical Gaussian-crossed current gradient identities

For the finite-cutoff retarded/advanced Born-Dyson Green functions, the common quadratic
spectral-center difference converts the two-resolvent first harmonics into a single-resolvent difference.
The integrated difference moment is then identified with the difference of the actual
radial scalar Green function derivatives, retaining the Fourier scale and momentum measure.

The first angular harmonic carries the diagonal Pauli components. The in-plane components
use the zeroth and second harmonics.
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

/-- Momentum-independent first-harmonic weight for either component and source direction. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
    (component : DiagonalPauliComponent) (source : Fin 2)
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
    (component : DiagonalPauliComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) : ℂ :=
  match component with
  | .scalar => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p
  | .z => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .z source v m probeEnergy broadening disorderStrength hbar pMax radius p

/-- Select the physical scalar or Pauli-z integrated crossed-current coefficient. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent
    (component : DiagonalPauliComponent) (source : Fin 2)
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
    (component : DiagonalPauliComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius p : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    let dR := finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicKernel
        component source v m probeEnergy broadening disorderStrength hbar pMax radius p =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
        (((p : ℂ) ^ 2) *
          polarFourierAngularKernel 1 (p * radius / hbar) *
          (dR⁻¹ - dA⁻¹)) := by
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
    simp only [bornDysonRadialCoefficients, diracGreenPauliCoefficients, hinv,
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

/-- The physical RA first-harmonic *difference moment*, with exactly
one radial physical momentum measure. It is the derivative kernel of
the R/A scalar Green function difference (before the explicit
derivative identification), not an independent reference Bessel model. -/
noncomputable def finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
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
    (component : DiagonalPauliComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent
        component source v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax := by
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
    hbroadening hdisorder hpMax]
  rw [intervalIntegral.integral_const_mul]
  ring

open MeasureTheory
open scoped Interval

/-- For the Born–Dyson scalar Green functions, the difference of first
harmonics gives the radial derivative of the retarded minus advanced response.
The factor of `I` comes from the positive Fourier phase. -/
theorem finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax =
      (hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffBornDysonScalarGreenFunction
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffBornDysonScalarGreenFunction
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius) := by
  let moment : SpectralSide → ℝ → ℂ := fun side p =>
    ((p : ℂ) ^ 2) *
      polarFourierAngularKernel 1 (p * radius / hbar) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
  have hc (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hderiv (side : SpectralSide) := differentiableAt_finiteCutoffBornDysonScalarGreenFunction
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have _hcont (side : SpectralSide) : Continuous (moment side) :=
    (continuous_firstHarmonicRadialWeight radius hbar).mul (hc side)
  have hmoment :
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ((∫ p in (0 : ℝ)..pMax, moment .retarded p) -
         (∫ p in (0 : ℝ)..pMax, moment .advanced p)) := by
    exact congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
      (finiteCutoffContinuumBornDyson_integral_radial_weight_mul_inv_sub
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
      (fun p : ℝ => (p : ℂ) ^ 2 * polarFourierAngularKernel 1 (p * radius / hbar))
      (continuous_firstHarmonicRadialWeight radius hbar))
  have hscaled (side : SpectralSide) :
      (hbar : ℂ) * deriv (fun r => finiteCutoffBornDysonScalarGreenFunction
        side v m probeEnergy broadening disorderStrength hbar pMax r) radius =
      Complex.I * (momentumMeasurePrefactor hbar : ℂ) * ∫ p in (0 : ℝ)..pMax, moment side p := by
    have _hd : DifferentiableAt ℝ (bornDysonScalarGreenFunction side v m probeEnergy broadening
        disorderStrength hbar pMax hbroadening hdisorder hpMax pMax) radius :=
      (radialFourierTransform_hasDerivAt _ hbar pMax (hc side) radius).differentiableAt
    simp only [finiteCutoffBornDysonScalarGreenFunction,
      dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
    exact radialFourierTransform_scaled_deriv _ hbar pMax (hc side) radius
  rw [hmoment, mul_sub (hbar : ℂ), hscaled, hscaled]
  ring

/-- Exact center-difference-weighted gradient identity for both first-harmonic components
and both source directions, without dividing by the gap. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent_gap_gradient
    (component : DiagonalPauliComponent) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * (finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent
        component source v m probeEnergy broadening disorderStrength hbar pMax radius) =
      finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicWeight
        component source v m probeEnergy broadening disorderStrength hbar pMax *
      ((hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffBornDysonScalarGreenFunction
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffBornDysonScalarGreenFunction
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius)) := by
  have _hderiv (side : SpectralSide) := differentiableAt_finiteCutoffBornDysonScalarGreenFunction
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [finiteCutoffContinuumBornDysonGaussianCrossedFirstHarmonicCurrent_gap_eq
    component source v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  rw [← finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
  ring

end

end QuantumTheory.Models.MassiveDirac
