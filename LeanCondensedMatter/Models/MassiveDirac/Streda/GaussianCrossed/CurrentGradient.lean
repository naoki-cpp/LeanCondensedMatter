import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import LeanCondensedMatter.Models.MassiveDirac.Propagator.RadialFourier.ResolventDifference
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGenerator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Physical Gaussian-crossed current gradient identities

For the finite-cutoff retarded/advanced Born-Dyson Green functions, the common quadratic
spectral gap converts the two-resolvent first harmonics into a single-resolvent difference.
The integrated difference moment is then identified with the difference of the actual
radial scalar Green-generator derivatives, retaining the Fourier scale and momentum measure.

The scalar and Pauli-z channels for source-x use the sums of effective energies and masses;
source-y uses the corresponding differences with its Pauli/Fourier phase.
These are exact spectral-gap-multiplied identities at finite broadening and cutoff.
No division by the gap, weak-disorder approximation, cutoff removal, or full matrix-current
gradient identity is asserted.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- The physical retarded/advanced Born-Dyson quadratic spectral gap.
It is independent of the radial momentum, even though each Dyson
spectral parameter depends on the fixed Born reference cutoff. -/
noncomputable def finiteCutoffContinuumBornDysonRASpectralGap
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
  (finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
    finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2) -
  (finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
    finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2)

/-- The *physical* RA two-resolvent radial weight is the spectral
difference of single Dyson resolvents. This equation stays valid even
if the spectral gap itself vanishes, because it is not divided out. -/
theorem finiteCutoffContinuumBornDysonRASpectralGap_mul_inv_product
    (v m probeEnergy broadening disorderStrength hbar pMax p : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      ((finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
       (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) =
      (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
      (finiteCutoffContinuumBornDysonDenominator
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  let eR : ℂ := finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let eA : ℂ := finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let mR : ℂ := finiteCutoffContinuumBornEffectiveMass
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let mA : ℂ := finiteCutoffContinuumBornEffectiveMass
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let sR : ℂ := eR ^ 2 - mR ^ 2
  let sA : ℂ := eA ^ 2 - mA ^ 2
  let q : ℂ := ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have hR : sR - q ≠ 0 := by
    simpa [sR, q, eR, mR, finiteCutoffContinuumBornDysonDenominator] using
      (finiteCutoffContinuumBornDysonDenominator_ne_zero
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
        hbroadening hdisorder hpMax)
  have hA : sA - q ≠ 0 := by
    simpa [sA, q, eA, mA, finiteCutoffContinuumBornDysonDenominator] using
      (finiteCutoffContinuumBornDysonDenominator_ne_zero
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
        hbroadening hdisorder hpMax)
  simpa [finiteCutoffContinuumBornDysonRASpectralGap,
    finiteCutoffContinuumBornDysonDenominator, sR, sA, q, eR, eA, mR, mA] using
    (massiveDiracUnitResolvent_inverse_sub sR sA q hR hA).symm

/-- Momentum-independent first-harmonic scalar weight for either in-plane source direction. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedScalarFirstHarmonicWeight
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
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
  if source = 0 then (v : ℂ) * (eR + eA) * factor
  else -Complex.I * ((v : ℂ) * (mA - mR) * factor)

/-- Momentum-independent first-harmonic Pauli-z weight for either in-plane source direction. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedZFirstHarmonicWeight
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) : ℂ :=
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
  if source = 0 then (v : ℂ) * (mR + mA) * factor
  else -Complex.I * ((v : ℂ) * (eA - eR) * factor)

/-- The scalar first-harmonic kernel becomes a single-resolvent difference after
multiplication by the physical spectral gap, for either source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedScalarKernel_gap_eq
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius p : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let dR := finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
        source v m probeEnergy broadening disorderStrength hbar pMax radius p =
      finiteCutoffContinuumBornDysonGaussianCrossedScalarFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
        (((p : ℂ) ^ 2) *
          polarFourierFirstCosineAngularKernel (p * radius / hbar) *
          (dR⁻¹ - dA⁻¹)) := by
  dsimp only
  have hgap := finiteCutoffContinuumBornDysonRASpectralGap_mul_inv_product
    v m probeEnergy broadening disorderStrength hbar pMax p
    hbroadening hdisorder hpMax
  simp only [finiteCutoffContinuumBornDysonGaussianCrossedScalarFirstHarmonicWeight,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient,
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

/-- The Pauli-z first-harmonic kernel becomes a single-resolvent difference after
multiplication by the physical spectral gap, for either source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedZKernel_gap_eq
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius p : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let dR := finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .z source v m probeEnergy broadening disorderStrength hbar pMax radius p =
      finiteCutoffContinuumBornDysonGaussianCrossedZFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
        (((p : ℂ) ^ 2) *
          polarFourierFirstCosineAngularKernel (p * radius / hbar) *
          (dR⁻¹ - dA⁻¹)) := by
  dsimp only
  have hgap := finiteCutoffContinuumBornDysonRASpectralGap_mul_inv_product
    v m probeEnergy broadening disorderStrength hbar pMax p
    hbroadening hdisorder hpMax
  simp only [finiteCutoffContinuumBornDysonGaussianCrossedZFirstHarmonicWeight,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient,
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
the R/A scalar Fourier-generator difference (before the explicit
derivative identification), not an independent reference Bessel model. -/
noncomputable def finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      ((p : ℂ) ^ 2) *
        polarFourierFirstCosineAngularKernel (p * radius / hbar) *
        ((finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
         (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)

/-- Lift a pointwise spectral-gap identity to an *integrated physical*
radial current coefficient. The same regulated radial measure appears
on both sides, and no improper-limit interchange is used. -/
private theorem massiveDiracRASpectralGap_mul_integral
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (weight : ℂ) (kernel : ℝ → ℂ)
    (hpoint : ∀ p : ℝ,
      finiteCutoffContinuumBornDysonRASpectralGap
          v m probeEnergy broadening disorderStrength hbar pMax * kernel p =
        weight * (((p : ℂ) ^ 2) *
          polarFourierFirstCosineAngularKernel (p * radius / hbar) *
          ((finiteCutoffContinuumBornDysonDenominator
            .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
           (finiteCutoffContinuumBornDysonDenominator
            .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹))) :
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax, kernel p) =
      weight * finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius := by
  unfold finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
  calc
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        (finiteCutoffContinuumBornDysonRASpectralGap
            v m probeEnergy broadening disorderStrength hbar pMax *
          (∫ p in (0 : ℝ)..pMax, kernel p)) := by ring
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        (∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRASpectralGap
            v m probeEnergy broadening disorderStrength hbar pMax * kernel p) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        (∫ p in (0 : ℝ)..pMax,
          weight * (((p : ℂ) ^ 2) *
            polarFourierFirstCosineAngularKernel (p * radius / hbar) *
            ((finiteCutoffContinuumBornDysonDenominator
              .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
             (finiteCutoffContinuumBornDysonDenominator
              .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹))) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro p _
      exact hpoint p
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      ring

/-- The integrated scalar first harmonic is the corresponding weight times the
physical R/A difference moment, for either source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedScalarCurrent_gap_eq
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        source v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornDysonGaussianCrossedScalarFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient_eq_radialKernel_integral
    source v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  apply massiveDiracRASpectralGap_mul_integral
  intro p
  exact finiteCutoffContinuumBornDysonGaussianCrossedScalarKernel_gap_eq
    source v m probeEnergy broadening disorderStrength hbar pMax radius p hbroadening hdisorder hpMax

/-- The integrated Pauli-z first harmonic is the corresponding weight times the
physical R/A difference moment, for either source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedZCurrent_gap_eq
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z source v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornDysonGaussianCrossedZFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    .z source v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  apply massiveDiracRASpectralGap_mul_integral
  intro p
  exact finiteCutoffContinuumBornDysonGaussianCrossedZKernel_gap_eq
    source v m probeEnergy broadening disorderStrength hbar pMax radius p hbroadening hdisorder hpMax

open MeasureTheory
open scoped Interval

/-- One causal Green-generator derivative equals its first-harmonic
moment after restoring the radial Fourier scale. This is a finite-cutoff
theorem and does not exchange a derivative with an improper integral. -/
private theorem finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    (hbar : ℂ) *
      deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax r) radius =
      Complex.I * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          ((p : ℂ) ^ 2) *
            polarFourierFirstCosineAngularKernel (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  have hderiv :=
    (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).deriv
  have hratio (p : ℝ) :
      (hbar : ℂ) * (((p / hbar : ℝ) : ℂ)) = (p : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hhbar]
  have hpoint (p : ℝ) :
      (hbar : ℂ) *
        (((p : ℂ) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) *
          (Complex.I * (((p / hbar : ℝ) : ℂ)) *
            polarFourierFirstCosineAngularKernel (p * radius / hbar))) =
      Complex.I * (((p : ℂ) ^ 2) *
        polarFourierFirstCosineAngularKernel (p * radius / hbar) *
        (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) := by
    calc
      _ = ((hbar : ℂ) * (((p / hbar : ℝ) : ℂ))) *
          (Complex.I * ((p : ℂ) *
            polarFourierFirstCosineAngularKernel (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)) := by ring
      _ = _ := by rw [hratio]; ring
  rw [hderiv]
  calc
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (hbar : ℂ) *
            (((p : ℂ) *
                (finiteCutoffContinuumBornDysonDenominator
                  side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) *
              (Complex.I * (((p / hbar : ℝ) : ℂ)) *
                polarFourierFirstCosineAngularKernel (p * radius / hbar))) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          Complex.I * (((p : ℂ) ^ 2) *
            polarFourierFirstCosineAngularKernel (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro p _
      exact hpoint p
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      ring

/-- The exact, physically normalized R/A first-harmonic difference is
the radial derivative of the **actual** retarded-minus-advanced scalar
Born-Dyson Green generators. The imaginary Fourier phase and hbar are
not discarded or absorbed into a new definition. -/
theorem finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
      v m probeEnergy broadening disorderStrength hbar pMax radius =
      (hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius) := by
  let moment : SpectralSide → ℝ → ℂ := fun side p =>
    ((p : ℂ) ^ 2) *
      polarFourierFirstCosineAngularKernel (p * radius / hbar) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
  have hcont (side : SpectralSide) : Continuous (moment side) := by
    have hden (p : ℝ) :
        finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax ≠ 0 :=
      finiteCutoffContinuumBornDysonDenominator_ne_zero
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax
        hbroadening hdisorder hpMax
    have hdenCont : Continuous (fun p : ℝ =>
        finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax) := by
      unfold finiteCutoffContinuumBornDysonDenominator
      fun_prop
    have hK : Continuous (fun p : ℝ =>
        polarFourierFirstCosineAngularKernel (p * radius / hbar)) :=
      continuous_polarFourierFirstCosineAngularKernel.comp (by fun_prop)
    change Continuous (fun p : ℝ =>
      ((p : ℂ) ^ 2 *
        polarFourierFirstCosineAngularKernel (p * radius / hbar)) *
        (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)
    exact ((Complex.continuous_ofReal.pow 2).mul hK).mul
      (hdenCont.inv₀ hden)
  have hRint : IntervalIntegrable (moment .retarded) volume 0 pMax :=
    (hcont .retarded).intervalIntegrable 0 pMax
  have hAint : IntervalIntegrable (moment .advanced) volume 0 pMax :=
    (hcont .advanced).intervalIntegrable 0 pMax
  have hmoment :
      finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
        v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ((∫ p in (0 : ℝ)..pMax, moment .retarded p) -
         (∫ p in (0 : ℝ)..pMax, moment .advanced p)) := by
    unfold finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
    calc
      _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax, moment .retarded p - moment .advanced p := by
          congr 1
          apply intervalIntegral.integral_congr
          intro p _
          dsimp [moment]
          ring
      _ = _ := by rw [intervalIntegral.integral_sub hRint hAint]
  have hR :=
    finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
      .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
      hhbar hbroadening hdisorder hpMax
  have hA :=
    finiteCutoffContinuumBornDysonScalarGenerator_scaled_deriv
      .advanced v m probeEnergy broadening disorderStrength hbar pMax radius
      hhbar hbroadening hdisorder hpMax
  calc
    Complex.I * finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment
      v m probeEnergy broadening disorderStrength hbar pMax radius =
      Complex.I * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ((∫ p in (0 : ℝ)..pMax, moment .retarded p) -
         (∫ p in (0 : ℝ)..pMax, moment .advanced p)) := by
      rw [hmoment]
      ring
    _ = (hbar : ℂ) *
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
        (hbar : ℂ) *
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius := by
          rw [hR, hA]
          dsimp [moment]
          ring
    _ = _ := by ring

/-- Exact spectral-gap-multiplied gradient identity for the scalar crossed current,
valid for either in-plane source direction without dividing by the gap. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedScalarCurrent_gap_gradient
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * (finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        source v m probeEnergy broadening disorderStrength hbar pMax radius) =
      finiteCutoffContinuumBornDysonGaussianCrossedScalarFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
      ((hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius)) := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedScalarCurrent_gap_eq
    source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
  rw [← finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax]
  ring

/-- Exact spectral-gap-multiplied gradient identity for the Pauli-z crossed current,
valid for either in-plane source direction without dividing by the gap. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedZCurrent_gap_gradient
    (source : Fin 2) (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Complex.I * (finiteCutoffContinuumBornDysonRASpectralGap
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z source v m probeEnergy broadening disorderStrength hbar pMax radius) =
      finiteCutoffContinuumBornDysonGaussianCrossedZFirstHarmonicWeight
        source v m probeEnergy broadening disorderStrength hbar pMax *
      ((hbar : ℂ) *
        (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius -
         deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius)) := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedZCurrent_gap_eq
    source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
  rw [← finiteCutoffContinuumBornDysonRAFirstHarmonicDifferenceMoment_eq_gradient
    v m probeEnergy broadening disorderStrength hbar pMax radius hhbar hbroadening hdisorder hpMax]
  ring

end

end QuantumTheory.Models.MassiveDirac
