import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RadialHarmonics
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial Gaussian crossed trace kernels

This module specializes the canonical Gaussian crossed `X` / `Psi` trace topology to
one-dimensional radial Green and current blocks. The massive-Dirac inversion laws handle
the negative-radius arguments in the X/Psi traces.

The first-harmonic Fourier recurrence gives K0-K2 moment identities for Green/current
Pauli minors in the antisymmetric Hall trace. The Cartesian-to-radial-axis identity
relates the two-dimensional trace to its radial form. Fourier coefficient properties
are supplied by the radial Green propagator and Gaussian-crossed harmonic layers.

No real-space angular integration, regulator limit, or conductivity normalization is
introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open PolarRadialKernels


/-- Pointwise crossed trace kernel written only in terms of the one-dimensional radial Green and
current blocks. Negative real-space arguments are represented by negative scalar radii. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceKernel
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  gaussianCrossedTraceKernel diagram
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun source ρ =>
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax ρ)
    radius

/-- The first-cosine Fourier moment equals a K0-K2 moment multiplied by
`i * (radius / hbar) / 2`. The identity requires no nonzero-radius hypothesis. -/
private theorem gaussianCrossedRadialFirstHarmonicIntegral_eq_difference
    (hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∫ p in (0 : ℝ)..pMax,
      (p : ℂ) *
        (polarFourierAngularKernel 1 (p * radius / hbar) * f p)) =
      ((Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 2 *
            ((polarFourierAngularKernel 0 (p * radius / hbar) -
                polarFourierAngularKernel 2 (p * radius / hbar)) * f p)) := by
  have hi := hf.intervalIntegrable (μ := volume) 0 pMax
  have _hfirst := intervalIntegrable_firstHarmonic hbar pMax radius hi
  have _hdiff := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius hi
  have h := integral_polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second
    hbar pMax radius f hi
  linear_combination (1 / 2 : ℂ) * h

/-- At negative real-space radius, the retarded or advanced Green Pauli-x
coefficient is a K0-K2 momentum moment times the first-harmonic Fourier factor.
The identity holds at finite cutoff and broadening with the physical momentum measure. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_negRadius_eq_k0_sub_k2
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let first := Complex.I * ((((-radius) / hbar : ℝ) : ℂ)) / 2
    let moment :=
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 2 *
            ((polarFourierAngularKernel 0 (p * (-radius) / hbar) -
              polarFourierAngularKernel 2 (p * (-radius) / hbar)) *
              finiteCutoffContinuumBornDysonPauliCoefficient .x
                side v m p 0 probeEnergy broadening disorderStrength hbar pMax)
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .x side v m probeEnergy broadening disorderStrength hbar pMax (-radius) =
      first * moment := by
  have hf := continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
    .x side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hi := intervalIntegrable_firstHarmonic hbar pMax (-radius) (hf.intervalIntegrable 0 pMax)
  have _hkernel : IntervalIntegrable
      (finiteCutoffContinuumBornDysonRadialGreenPauliKernel
        .x side v m probeEnergy broadening disorderStrength hbar pMax (-radius)) volume 0 pMax := hi
  have h :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      .x side v m probeEnergy broadening disorderStrength hbar pMax (-radius)
      hbroadening hdisorder hpMax
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData] at h
  have _hdiff := intervalIntegrable_zerothSubSecondHarmonic hbar pMax (-radius)
    (hf.intervalIntegrable 0 pMax)
  rw [gaussianCrossedRadialFirstHarmonicIntegral_eq_difference hbar pMax (-radius) _ hf] at h
  dsimp only
  rw [h]
  ring

/-- The scalar-x Green minor in the X Hall trace is a K0-K2 momentum
moment times the common first-harmonic Fourier factor at finite regulators. -/
theorem finiteCutoffContinuumBornDysonRadialGreen_ra_scalar_x_minor_eq_k0_sub_k2
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let moment := fun side : SpectralSide =>
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 2 *
            ((polarFourierAngularKernel 0 (p * (-radius) / hbar) -
              polarFourierAngularKernel 2 (p * (-radius) / hbar)) *
              finiteCutoffContinuumBornDysonPauliCoefficient .x
                side v m p 0 probeEnergy broadening disorderStrength hbar pMax)
    let first := Complex.I * ((((-radius) / hbar : ℝ) : ℂ)) / 2
    let rx := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
      .x .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    let ax := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
      .x .advanced v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    let r0 := finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
      .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    let a0 := finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
      .advanced v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    a0 * rx - r0 * ax =
      first * (a0 * moment .retarded - r0 * moment .advanced) := by
  have _hdiff (side : SpectralSide) :=
    intervalIntegrable_zerothSubSecondHarmonic hbar pMax (-radius)
      ((continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
        .x side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax).intervalIntegrable
        0 pMax)
  have hx (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_negRadius_eq_k0_sub_k2
      side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only at hx ⊢
  rw [hx .retarded, hx .advanced]
  ring

/-- The Pauli-z/source-current minor appearing in the regulated crossed X Hall
trace has a common first-harmonic factor. The two source-z current coefficients
reduce from K1 to K0-K2 momentum integrals via the exact Fourier recurrence.

The identity uses the factor `i (radius / hbar) / 2` for nonzero `hbar`,
including at zero radius. Each current block carries its
physical momentum-measure prefactor. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_z_minor_eq_k0_sub_k2
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let aA := fun p : ℝ =>
      finiteCutoffContinuumBornDysonScalarCoefficient
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let aR := fun p : ℝ =>
      finiteCutoffContinuumBornDysonScalarCoefficient
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let bA := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .x
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let bR := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .x
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .z
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dR := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .z
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    have hs (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
      side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
      continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
        axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    let moment := fun (f : ℝ → ℂ) (hf : Continuous f) =>
      have _hi := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius
        (hf.intervalIntegrable 0 pMax)
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 2 *
            ((polarFourierAngularKernel 0 (p * radius / hbar) -
              polarFourierAngularKernel 2 (p * radius / hbar)) * f p)
    let zX := moment (fun p => (bR p * dA p + bA p * dR p) * factor)
      ((((hp .x .retarded).fun_mul (hp .z .advanced)).fun_add
        ((hp .x .advanced).fun_mul (hp .z .retarded))).mul_const factor)
    let zY := moment (fun p => (-Complex.I * (aA p * bR p - aR p * bA p)) * factor)
      (((((hs .advanced).fun_mul (hp .x .retarded)).fun_sub
        ((hs .retarded).fun_mul (hp .x .advanced))).const_mul (-Complex.I)).mul_const factor)
    let first := Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2
    let uY := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let wY := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    wY * finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z 0 v m probeEnergy broadening disorderStrength hbar pMax radius -
      uY * finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z 1 v m probeEnergy broadening disorderStrength hbar pMax radius =
      first * (wY * zX - uY * zY) := by
  have hs (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  have hX := (((hp .x .retarded).fun_mul (hp .z .advanced)).fun_add
    ((hp .x .advanced).fun_mul (hp .z .retarded))).mul_const factor
  have hY := ((((hs .advanced).fun_mul (hp .x .retarded)).fun_sub
    ((hs .retarded).fun_mul (hp .x .advanced))).const_mul (-Complex.I)).mul_const factor
  have hiX := intervalIntegrable_firstHarmonic hbar pMax radius (hX.intervalIntegrable 0 pMax)
  have hiY := intervalIntegrable_firstHarmonic hbar pMax radius (hY.intervalIntegrable 0 pMax)
  have _hkX : IntervalIntegrable
      (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .z 0 v m probeEnergy broadening disorderStrength hbar pMax radius) volume 0 pMax := hiX
  have _hkY : IntervalIntegrable
      (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .z 1 v m probeEnergy broadening disorderStrength hbar pMax radius) volume 0 pMax := hiY
  have _hdX := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius (hX.intervalIntegrable 0 pMax)
  have _hdY := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius (hY.intervalIntegrable 0 pMax)
  have hzX := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    .z 0 v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hzY := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    .z 1 v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  erw [gaussianCrossedRadialFirstHarmonicIntegral_eq_difference hbar pMax radius _ hX] at hzX
  erw [gaussianCrossedRadialFirstHarmonicIntegral_eq_difference hbar pMax radius _ hY] at hzY
  dsimp only [factor] at hzX hzY ⊢
  rw [hzX, hzY]
  ring

/-- The retarded/advanced Green transverse minor in the physical X Hall
amplitude has only K0 and K2 momentum moments. The first-harmonic
in-plane components share the explicit factor `i * (radius / hbar) / 2`,
which is factored out before the remaining real-space radius integral.

The identity is pointwise in the real-space radius at finite regulators,
with a physical Fourier momentum-measure prefactor in each Green block.
The real-space radial integral is not evaluated. -/
theorem finiteCutoffContinuumBornDysonRadialGreen_ra_xz_minor_eq_harmonic_moments
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let prefactor := (((momentumMeasurePrefactor hbar : ℝ) : ℂ))
    let bR := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .x
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let bA := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .x
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dR := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .z
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let dA := fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient .z
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let first := Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2
    have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
      continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
        axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    let secondMoment := fun (f : ℝ → ℂ) (hf : Continuous f) =>
      have _hi := intervalIntegrable_zerothSubSecondHarmonic hbar pMax radius
        (hf.intervalIntegrable 0 pMax)
      prefactor * ∫ p in (0 : ℝ)..pMax,
        (p : ℂ) ^ 2 *
          ((polarFourierAngularKernel 0 (p * radius / hbar) -
            polarFourierAngularKernel 2 (p * radius / hbar)) * f p)
    let zerothMoment := fun (f : ℝ → ℂ) (hf : Continuous f) =>
      have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 0 (p * radius / hbar)) :=
        (continuous_polarFourierAngularKernel 0).comp (by fun_prop)
      have _hi := (Complex.continuous_ofReal.fun_mul (hk.fun_mul hf)).intervalIntegrable
        (μ := volume) 0 pMax
      prefactor * ∫ p in (0 : ℝ)..pMax,
        (p : ℂ) * (polarFourierAngularKernel 0 (p * radius / hbar) * f p)
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .x .retarded v m probeEnergy broadening disorderStrength hbar pMax radius *
      finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .z .advanced v m probeEnergy broadening disorderStrength hbar pMax radius -
      finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .z .retarded v m probeEnergy broadening disorderStrength hbar pMax radius *
      finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .x .advanced v m probeEnergy broadening disorderStrength hbar pMax radius =
      first * (secondMoment bR (hp .x .retarded) * zerothMoment dA (hp .z .advanced) -
        zerothMoment dR (hp .z .retarded) * secondMoment bA (hp .x .advanced)) := by
  have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 0 (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel 0).comp (by fun_prop)
  have hi (side : SpectralSide) :=
    (Complex.continuous_ofReal.fun_mul (hk.fun_mul (hp .z side))).intervalIntegrable (μ := volume) 0 pMax
  have _hkernel (side : SpectralSide) : IntervalIntegrable
      (finiteCutoffContinuumBornDysonRadialGreenPauliKernel
        .z side v m probeEnergy broadening disorderStrength hbar pMax radius) volume 0 pMax := hi side
  have _hdiff (side : SpectralSide) (r : ℝ) :=
    intervalIntegrable_zerothSubSecondHarmonic hbar pMax r ((hp .x side).intervalIntegrable 0 pMax)
  have hx (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_negRadius_eq_k0_sub_k2
      side v m probeEnergy broadening disorderStrength hbar pMax (-radius)
      hbroadening hdisorder hpMax
  have hz (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      .z side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData] at hz
  simp only [neg_neg] at hx
  dsimp only at hx hz ⊢
  rw [hx .retarded, hx .advanced, hz .retarded, hz .advanced]
  ring

/-- On the real-space radial axis, the two-dimensional crossed trace kernel equals
the trace of the radial Green and current blocks. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_radialAxis_eq
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius 0) =
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax radius := by
  have hneg := neg_polarPoint2D radius 0
  cases diagram <;>
    simp only [finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceKernel,
      gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord] <;>
    rw [hneg] <;>
    simp only [finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq,
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_radialAxis_eq]


end

end QuantumTheory.Models.MassiveDirac
