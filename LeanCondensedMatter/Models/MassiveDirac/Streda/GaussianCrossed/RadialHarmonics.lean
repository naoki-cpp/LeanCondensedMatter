import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Green.RadialPauli
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RadialMoments
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.RadialGreen
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gaussian-crossed radial current Fourier harmonics

The finite-cutoff current blocks admit explicit first-harmonic and diagonal K0/K2 radial
coefficient identities. Their source/Pauli symmetries and origin selection rules are proved here,
upstream of the X/Psi trace-kernel reductions. The common Born–Dyson RA radial moments
and logarithmic primitives are imported from the Disorder owner rather than proved in
this Gaussian-crossed module. Physical regulators remain explicit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open PolarRadialKernels

/-- Canonical regulated K0/K1/K2 Fourier moments of the Gaussian-crossed current.
The momentum-measure factor occurs once in each moment. -/
structure GaussianCrossedRadialCurrentFourierMoments where
  /-- Zeroth-harmonic isotropic channel of the diagonal current block. -/
  isotropic : ℂ
  /-- Second-cosine-harmonic anisotropic channel of the diagonal current block. -/
  anisotropic : ℂ
  /-- First-cosine-harmonic scalar–in-plane-Pauli current channel. -/
  firstX : ℂ
  /-- First-cosine-harmonic in-plane–out-of-plane-Pauli current channel. -/
  firstY : ℂ
  /-- Zeroth-harmonic transverse scalar–out-of-plane-Pauli current channel. -/
  transverse : ℂ

/-- Current Fourier moments shared by the X and Psi Gaussian-crossed radial traces. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    GaussianCrossedRadialCurrentFourierMoments :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let advanced := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRadialPauliData
      .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRadialPauliData
      .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  have hs (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp (by fun_prop)
  let moment (n : ℕ) (w f : ℝ → ℂ) (hw : Continuous w) (hf : Continuous f) : ℂ :=
    have _hi := (hw.fun_mul ((hk n).fun_mul (hf.mul_const factor))).intervalIntegrable (μ := volume) 0 pMax
    (momentumMeasurePrefactor hbar : ℂ) *
      ∫ p in (0 : ℝ)..pMax, w p * (polarFourierAngularKernel n (p * radius / hbar) * (f p * factor))
  let twiceMomentum (p : ℝ) := 2 * (p : ℂ)
  have htwice : Continuous twiceMomentum := Complex.continuous_ofReal.const_mul 2
  { isotropic := moment 0 twiceMomentum
      (fun p => (advanced p).1 * (retarded p).1 - ((advanced p).2 .z) * ((retarded p).2 .z))
      htwice (((hs .advanced).fun_mul (hs .retarded)).fun_sub
        ((hp .z .advanced).fun_mul (hp .z .retarded)))
    anisotropic := moment 2 twiceMomentum
      (fun p => ((advanced p).2 .x) * ((retarded p).2 .x))
      htwice ((hp .x .advanced).fun_mul (hp .x .retarded))
    firstX := moment 1 Complex.ofReal
      (fun p => (retarded p).1 * ((advanced p).2 .x) + (advanced p).1 * ((retarded p).2 .x))
      Complex.continuous_ofReal (((hs .retarded).fun_mul (hp .x .advanced)).fun_add
        ((hs .advanced).fun_mul (hp .x .retarded)))
    firstY := moment 1 Complex.ofReal
      (fun p => -Complex.I * (((retarded p).2 .x) * ((advanced p).2 .z) - ((advanced p).2 .x) * ((retarded p).2 .z)))
      Complex.continuous_ofReal ((((hp .x .retarded).fun_mul (hp .z .advanced)).fun_sub
        ((hp .x .advanced).fun_mul (hp .z .retarded))).const_mul (-Complex.I))
    transverse := moment 0 Complex.ofReal
      (fun p => Complex.I * ((retarded p).1 * ((advanced p).2 .z) - (advanced p).1 * ((retarded p).2 .z)))
      Complex.continuous_ofReal ((((hs .retarded).fun_mul (hp .z .advanced)).fun_sub
        ((hs .advanced).fun_mul (hp .z .retarded))).const_mul Complex.I) }

/-- Integrability of the four first-harmonic channel kernels, in scalar and Pauli-z order. -/
private theorem intervalIntegrable_gaussianCrossed_first_harmonics
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let advanced := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .advanced v m p probeEnergy broadening disorderStrength hbar pMax
    let retarded := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .retarded v m p probeEnergy broadening disorderStrength hbar pMax
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
      (((retarded p).1 * ((advanced p).2 .x) + (advanced p).1 * ((retarded p).2 .x)) * factor))) volume 0 pMax ∧
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
      ((-Complex.I *
        (((retarded p).2 .x) * ((advanced p).2 .z) - ((advanced p).2 .x) * ((retarded p).2 .z))) * factor))) volume 0 pMax ∧
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
      ((((retarded p).2 .x) * ((advanced p).2 .z) + ((advanced p).2 .x) * ((retarded p).2 .z)) * factor))) volume 0 pMax ∧
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
      ((-Complex.I *
        ((advanced p).1 * ((retarded p).2 .x) - (retarded p).1 * ((advanced p).2 .x))) * factor))) volume 0 pMax := by
  intro factor advanced retarded
  have hs (i : Fin 2) :=
    (continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
      i v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).intervalIntegrable (μ := volume) 0 pMax
  have hz (i : Fin 2) :=
    (continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .z i v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).intervalIntegrable (μ := volume) 0 pMax
  exact ⟨hs 0, hs 1, hz 0, hz 1⟩

/-- The four non-diagonal first-harmonic channels of the regulated Gaussian-crossed
radial current are exact source-resolved scalar momentum integrals. The source-x and
source-y Pauli-scalar and Pauli-z components all use the same Fourier K1 kernel,
with distinct spectral coefficient combinations and signs.

These finite-cutoff identities reuse the physical Fourier momentum measure and do
not evaluate the radial integrals or remove the regulators. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_first_harmonic_channels
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let advanced := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .advanced v m p probeEnergy broadening disorderStrength hbar pMax
    let retarded := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .retarded v m p probeEnergy broadening disorderStrength hbar pMax
    have hi := intervalIntegrable_gaussianCrossed_first_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    have _hx := hi.1
    have _hy := hi.2.1
    have _hzx := hi.2.2.1
    have _hzy := hi.2.2.2
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        0 v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
            (((retarded p).1 * ((advanced p).2 .x) + (advanced p).1 * ((retarded p).2 .x)) * factor))) ∧
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        1 v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
            ((-Complex.I *
              (((retarded p).2 .x) * ((advanced p).2 .z) - ((advanced p).2 .x) * ((retarded p).2 .z))) * factor))) ∧
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z 0 v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
            ((((retarded p).2 .x) * ((advanced p).2 .z) + ((advanced p).2 .x) * ((retarded p).2 .z)) * factor))) ∧
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .z 1 v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * (polarFourierAngularKernel 1 (p * radius / hbar) *
            ((-Complex.I *
              ((advanced p).1 * ((retarded p).2 .x) - (retarded p).1 * ((advanced p).2 .x))) * factor))) := by
  intro factor advanced retarded hi hx hy hzx hzy
  have hs (i : Fin 2) :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient_eq_radialKernel_integral
      i v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hz (i : Fin 2) :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .z i v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  exact ⟨hs 0, hs 1, hz 0, hz 1⟩

/-- The zeroth-radius crossed-current block has neither a Pauli-scalar nor a
longitudinal Pauli-z component. Both channels carry the first angular Fourier
harmonic, which vanishes at the origin before momentum integration.

This is an exact finite-broadening, finite-cutoff selection rule; it does not
require a real-space regulator limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_origin_scalar_and_z_eq_zero
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
      source v m probeEnergy broadening disorderStrength hbar pMax 0 = 0) ∧
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .z source v m probeEnergy broadening disorderStrength hbar pMax 0 = 0) := by
  constructor
  · rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient_eq_radialKernel_integral
      source v m probeEnergy broadening disorderStrength hbar pMax 0
      hbroadening hdisorder hpMax]
    simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel]
  · rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .z source v m probeEnergy broadening disorderStrength hbar pMax 0
      hbroadening hdisorder hpMax]
    simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel]

/-- The pointwise transverse antisymmetry survives radial momentum integration in the
physical finite-broadening finite-cutoff regime. It reduces the number of independent
crossed-current coefficients needed for the `X` and `Psi` trace evaluations. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_y_zero_eq_neg_x_one
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius =
      -finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius := by
  have _hc (axis : InternalSpace.PauliAxis) (source : Fin 2) := continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
    axis source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax]
  simp_rw [
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_y_zero_eq_neg_x_one]
  simp

/-- Integrability of the regulated isotropic and anisotropic diagonal channels. -/
private theorem intervalIntegrable_gaussianCrossed_diagonal_harmonics
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let advanced := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .advanced v m p probeEnergy broadening disorderStrength hbar pMax
    let retarded := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .retarded v m p probeEnergy broadening disorderStrength hbar pMax
    IntervalIntegrable (fun p : ℝ => 2 * (p : ℂ) *
      (polarFourierAngularKernel 0 (p * radius / hbar) *
        (((advanced p).1 * (retarded p).1 - ((advanced p).2 .z) * ((retarded p).2 .z)) * factor)))
      volume 0 pMax ∧
    IntervalIntegrable (fun p : ℝ => 2 * (p : ℂ) *
      (polarFourierAngularKernel 2 (p * radius / hbar) *
        (((advanced p).2 .x) * ((retarded p).2 .x) * factor))) volume 0 pMax := by
  intro factor advanced retarded
  have hs (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hp (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp (by fun_prop)
  have hw := Complex.continuous_ofReal.const_mul (2 : ℂ)
  exact ⟨(hw.mul ((hk 0).mul ((((hs .advanced).mul (hs .retarded)).sub
      ((hp .z .advanced).mul (hp .z .retarded))).mul_const factor))).intervalIntegrable _ _,
    (hw.mul ((hk 2).mul (((hp .x .advanced).mul (hp .x .retarded)).mul_const factor))).intervalIntegrable _ _⟩

/-- Finite-cutoff diagonal crossed-current Pauli coefficients split after radial momentum
integration into independent zeroth- and second-harmonic integrals. No momentum measure is
added beyond that already present in the real-space Fourier current blocks.

This does not evaluate the integrals or remove the regulators. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_harmonics
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let advanced := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .advanced v m p probeEnergy broadening disorderStrength hbar pMax
    let retarded := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialPauliData
        .retarded v m p probeEnergy broadening disorderStrength hbar pMax
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    have hi := intervalIntegrable_gaussianCrossed_diagonal_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    have _hi0 := hi.1
    have _hi2 := hi.2
    (jxx + jyy =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          2 * (p : ℂ) *
            (polarFourierAngularKernel 0 (p * radius / hbar) *
              (((advanced p).1 * (retarded p).1 - ((advanced p).2 .z) * ((retarded p).2 .z)) * factor))) ∧
    (jxx - jyy =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          2 * (p : ℂ) *
            (polarFourierAngularKernel 2 (p * radius / hbar) *
              (((advanced p).2 .x) * ((retarded p).2 .x) * factor))) := by
  intro factor advanced retarded jxx jyy hi hi0 hi2
  have hkernel (axis : InternalSpace.PauliAxis) (source : Fin 2) :=
    (continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      axis source v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).intervalIntegrable (μ := volume) 0 pMax
  have hxx := hkernel .x 0
  have hyy := hkernel .y 1
  have hxxEq :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hyyEq :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only [jxx, jyy]
  constructor
  · rw [
      hxxEq, hyyEq,
      ← mul_add, ← intervalIntegral.integral_add hxx hyy]
    apply congrArg (fun z : ℂ => (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) * z)
    apply intervalIntegral.integral_congr
    intro p _
    exact
      (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_diagonal_harmonics
        v m probeEnergy broadening disorderStrength hbar pMax radius p).1
  · rw [
      hxxEq, hyyEq,
      ← mul_sub, ← intervalIntegral.integral_sub hxx hyy]
    apply congrArg (fun z : ℂ => (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) * z)
    apply intervalIntegral.integral_congr
    intro p _
    exact
      (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_diagonal_harmonics
        v m probeEnergy broadening disorderStrength hbar pMax radius p).2

/-- The two independent diagonal Gaussian-crossed current harmonics have a
single finite-broadening RA Dyson denominator. Their K0 numerator is the
effective-energy product minus the effective-mass product, while the K2
numerator is the squared in-plane Dirac momentum. The Fourier momentum
measure and disorder/current factor are unchanged. The finite regulator
ensures nonvanishing of the product throughout the momentum window. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_ra_denominator_harmonics
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let denominator := fun p : ℝ =>
      finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
        v m p probeEnergy broadening disorderStrength hbar pMax
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    (jxx + jyy =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          2 * (p : ℂ) *
            (polarFourierAngularKernel 0 (p * radius / hbar) *
              ((denominator p)⁻¹ * (energyA * energyR - massA * massR) * factor))) ∧
    (jxx - jyy =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          2 * (p : ℂ) *
            (polarFourierAngularKernel 2 (p * radius / hbar) *
              ((denominator p)⁻¹ * (((v * p : ℝ) : ℂ) ^ 2) * factor))) := by
  obtain ⟨_hi0, _hi2⟩ := intervalIntegrable_gaussianCrossed_diagonal_harmonics
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  intro factor energyA energyR massA massR denominator jxx jyy
  have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp (by fun_prop)
  have hp := continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
    v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hw := Complex.continuous_ofReal.const_mul (2 : ℂ)
  have _hd0 := hw.fun_mul ((hk 0).fun_mul ((hp.mul_const (energyA * energyR - massA * massR)).mul_const factor))
  have _hd2 := hw.fun_mul ((hk 2).fun_mul ((hp.fun_mul
    (show Continuous (fun p : ℝ => ((v * p : ℝ) : ℂ) ^ 2) by fun_prop)).mul_const factor))
  have hden (p : ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have h :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only at h
  dsimp only [jxx, jyy, denominator, energyA, energyR, massA, massR, factor]
  constructor
  · rw [h.1]
    apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [finiteCutoffContinuumBornDysonRadialPauliData]
    rw [finiteCutoffContinuumBornDysonRadial_ra_scalar_sub_z_product_eq
      v m p probeEnergy broadening disorderStrength hbar pMax (hden p)]
  · rw [h.2]
    apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [finiteCutoffContinuumBornDysonRadialPauliData]
    rw [finiteCutoffContinuumBornDysonRadial_ra_x_product_eq
      v m p probeEnergy broadening disorderStrength hbar pMax (hden p)]

/-- The two physical diagonal crossed-current harmonics, after multiplication
by the finite-regulator RA spectral-center gap, become differences of
single-side radial Dyson resolvent moments. The exact J0 and -J2 Fourier--Bessel weights retain
their independent spectral numerator, current factor, and one momentum
measure each. No division by the center gap or regulator limit is used. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_spectral_difference
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let gap := energyA ^ 2 - massA ^ 2 - (energyR ^ 2 - massR ^ 2)
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    let k0Weight := fun p : ℝ =>
      2 * (p : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ)) *
        ((energyA * energyR - massA * massR) * factor)
    let k2Weight := fun p : ℝ =>
      2 * (p : ℂ) * (-(((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 2 ((p * radius / hbar : ℝ) : ℂ))) *
        ((((v * p : ℝ) : ℂ) ^ 2) * factor)
    (gap * (jxx + jyy) =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          k0Weight p *
            ((finiteCutoffContinuumBornDysonDenominator
                .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
              (finiteCutoffContinuumBornDysonDenominator
                .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)) ∧
    (gap * (jxx - jyy) =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          k2Weight p *
            ((finiteCutoffContinuumBornDysonDenominator
                .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
              (finiteCutoffContinuumBornDysonDenominator
                .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)) := by
  intro energyR energyA massR massA factor gap jxx jyy k0Weight k2Weight
  have _hden (p : ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hdiag :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_ra_denominator_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hkernel (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp (by fun_prop)
  have hprod := continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
    v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hmoment (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :=
    ((continuous_const (y := (2 : ℂ))).fun_mul Complex.continuous_ofReal).fun_mul
      ((hkernel n).fun_mul ((hprod.fun_mul hu).fun_mul (continuous_const (y := factor))))
  have _hm0 := hmoment 0 (fun _ => energyA * energyR - massA * massR) continuous_const
  have _hm2 := hmoment 2 (fun p => (((v * p : ℝ) : ℂ) ^ 2)) (by fun_prop)
  have hweight (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
      IntervalIntegrable (fun p : ℝ =>
        2 * (p : ℂ) * polarFourierAngularKernel n (p * radius / hbar) * (u p * factor))
        volume 0 pMax := by
    exact (((continuous_const.mul Complex.continuous_ofReal).mul (hkernel n)).mul
      (hu.mul continuous_const)).intervalIntegrable _ _
  have hw0 := hweight 0 (fun _ => energyA * energyR - massA * massR) continuous_const
  have hw2 := hweight 2 (fun p => (((v * p : ℝ) : ℂ) ^ 2)) (by fun_prop)
  dsimp only at hdiag
  have hmul (x y d z f : ℂ) : x * (y * (d * z * f)) = x * y * (z * f) * d := by ring
  simp_rw [hmul] at hdiag
  have _hp0 := hw0.mul_continuousOn hprod.continuousOn
  have _hp2 := hw2.mul_continuousOn hprod.continuousOn
  simp only [polarFourierAngularKernel_eq_besselJ, Nat.cast_zero, Nat.cast_ofNat, pow_zero,
    Complex.I_sq, mul_one, mul_neg_one, neg_mul ((2 * Real.pi : ℝ) : ℂ)] at hdiag hw0 hw2
  have hc (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hdiff := (hc .retarded).fun_sub (hc .advanced)
  have _hd0 := hw0.mul_continuousOn hdiff.continuousOn
  have _hd2 := hw2.mul_continuousOn hdiff.continuousOn
  have _hb0 := hw0.mul_continuousOn hprod.continuousOn
  have _hb2 := hw2.mul_continuousOn hprod.continuousOn
  have hk0 :=
    finiteCutoffContinuumBornDysonRadial_ra_weighted_moment_mul_center_gap
      v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax k0Weight hw0
  have hk2 :=
    finiteCutoffContinuumBornDysonRadial_ra_weighted_moment_mul_center_gap
      v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax k2Weight hw2
  dsimp only at hk0 hk2 ⊢
  constructor
  · rw [hdiag.1, mul_left_comm gap, hk0]
  · rw [hdiag.2, mul_left_comm gap, hk2]

/-- At zero real-space separation, rotational isotropy forces equality of the
two diagonal in-plane crossed-current Pauli coefficients. This holds before any
momentum-cutoff, broadening, or weak-disorder limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_origin_diagonal_eq
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .x 0 v m probeEnergy broadening disorderStrength hbar pMax 0 =
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .y 1 v m probeEnergy broadening disorderStrength hbar pMax 0 := by
  obtain ⟨_hi0, _hi2⟩ := intervalIntegrable_gaussianCrossed_diagonal_harmonics
    v m probeEnergy broadening disorderStrength hbar pMax 0 hbroadening hdisorder hpMax
  have h :=
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax 0
      hbroadening hdisorder hpMax).2
  dsimp only at h
  simpa [polarFourierSecondCosineAngularKernel_zero, sub_eq_zero] using h

/-- At zero real-space separation, the isotropic Gaussian-crossed current
is an exactly evaluated finite-cutoff RA radial moment. Both diagonal
Pauli coefficients agree by rotational symmetry. The original physical
Fourier measure occurs only once, and the RA spectral-center gap is
retained on the left rather than inverted. The complex logarithms use
the finite-broadening Dyson branch criterion. Neither a nonzero-radius
K0/K2 moment nor a complete X/Psi Hall diagram is evaluated here. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_origin_diagonal_mul_center_gap_eq_log
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterR : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re)
    (hcenterA : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let gap := energyA ^ 2 - massA ^ 2 - (energyR ^ 2 - massR ^ 2)
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let logDiff :=
      (Complex.log (finiteCutoffContinuumBornDysonDenominator
          .retarded v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
        Complex.log (finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax)) -
      (Complex.log (finiteCutoffContinuumBornDysonDenominator
          .advanced v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
        Complex.log (finiteCutoffContinuumBornDysonDenominator
          .advanced v m 0 0 probeEnergy broadening disorderStrength hbar pMax))
    let value := (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
      (((2 * Real.pi : ℝ) : ℂ)) *
      ((energyA * energyR - massA * massR) * factor) *
      (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) * logDiff)
    (gap *
        finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .x 0 v m probeEnergy broadening disorderStrength hbar pMax 0 = value) ∧
      (gap *
        finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .y 1 v m probeEnergy broadening disorderStrength hbar pMax 0 = value) := by
  intro energyR energyA massR massA gap factor logDiff value
  let measure := (((momentumMeasurePrefactor hbar : ℝ) : ℂ))
  let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
    .x 0 v m probeEnergy broadening disorderStrength hbar pMax 0
  let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
    .y 1 v m probeEnergy broadening disorderStrength hbar pMax 0
  let denominator := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax
  have _hn (p : ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hp : Continuous (fun p => (denominator p)⁻¹) :=
    continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 0 (p * 0 / hbar)) :=
    (continuous_polarFourierAngularKernel 0).comp (by fun_prop)
  have _hi := ((Complex.continuous_ofReal.const_mul (2 : ℂ)).fun_mul
    (hk.fun_mul ((hp.mul_const (energyA * energyR - massA * massR)).mul_const factor))).intervalIntegrable
      (μ := volume) 0 pMax
  have _hp := (Complex.continuous_ofReal.fun_mul hp).intervalIntegrable (μ := volume) 0 pMax
  have _hs := _hp.const_mul (2 * (((2 * Real.pi : ℝ) : ℂ)) *
    ((energyA * energyR - massA * massR) * factor))
  have hdiag :=
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_ra_denominator_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax 0
      hbroadening hdisorder hpMax).1
  have hsymm :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_origin_diagonal_eq
      v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hlog :=
    finiteCutoffContinuumBornDysonRadial_ra_pole_moment_mul_center_gap_eq_log
      v m probeEnergy broadening disorderStrength hbar pMax
      hvelocity hbroadening hdisorder hpMax hcenterR hcenterA
  dsimp only at hdiag hlog hsymm ⊢
  change jxx + jyy = measure *
      (∫ p in (0 : ℝ)..pMax, 2 * (p : ℂ) *
        (polarFourierAngularKernel 0 (p * 0 / hbar) *
          ((denominator p)⁻¹ * (energyA * energyR - massA * massR) * factor))) at hdiag
  change jxx = jyy at hsymm
  change gap * (∫ p in (0 : ℝ)..pMax, (p : ℂ) * (denominator p)⁻¹) =
    -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) * logDiff at hlog
  have hrad :
      (∫ p in (0 : ℝ)..pMax, 2 * (p : ℂ) *
        (polarFourierAngularKernel 0 (p * 0 / hbar) *
          ((denominator p)⁻¹ * (energyA * energyR - massA * massR) * factor))) =
      (2 * (((2 * Real.pi : ℝ) : ℂ)) *
        ((energyA * energyR - massA * massR) * factor)) *
        (∫ p in (0 : ℝ)..pMax, (p : ℂ) * (denominator p)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    simp only [mul_zero, zero_div, polarFourierZerothAngularKernel_zero]
    ring
  have hsum : gap * (jxx + jyy) = 2 * value := by
    rw [hdiag, hrad]
    dsimp only [value]
    rw [← hlog]
    ring
  change (gap * jxx = value) ∧ (gap * jyy = value)
  constructor
  · linear_combination (1 / 2 : ℂ) * hsum + (gap / 2) * hsymm
  · linear_combination (1 / 2 : ℂ) * hsum - (gap / 2) * hsymm

/-- In the positive-real-spectral-center regime the finite-broadening RA
center gap is nonzero. Hence both physical origin crossed-current diagonal
coefficients have an explicit value, rather than only a gap-multiplied
identity. The physical Fourier measure appears once. The formula does not
evaluate nonzero-radius Fourier kernels or take disorder/regulator limits. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_origin_diagonal_eq_log
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterR : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re)
    (hcenterA : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let gap := finiteCutoffContinuumBornDysonRACenterDifference
      v m probeEnergy broadening disorderStrength hbar pMax
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let logDiff :=
      (Complex.log (finiteCutoffContinuumBornDysonDenominator
          .retarded v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
        Complex.log (finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax)) -
      (Complex.log (finiteCutoffContinuumBornDysonDenominator
          .advanced v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
        Complex.log (finiteCutoffContinuumBornDysonDenominator
          .advanced v m 0 0 probeEnergy broadening disorderStrength hbar pMax))
    let value := gap⁻¹ * ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
      (((2 * Real.pi : ℝ) : ℂ)) *
      ((energyA * energyR - massA * massR) * factor) *
      (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) * logDiff))
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .x 0 v m probeEnergy broadening disorderStrength hbar pMax 0 = value) ∧
      (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .y 1 v m probeEnergy broadening disorderStrength hbar pMax 0 = value) := by
  intro energyR energyA massR massA gap factor logDiff value
  have hgap : gap ≠ 0 :=
    finiteCutoffContinuumBornDysonRACenterDifference_ne_zero_of_re_pos
      v m probeEnergy broadening disorderStrength hbar pMax
      hvelocity hbroadening hdisorder hpMax hcenterR
  have h := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_origin_diagonal_mul_center_gap_eq_log
    v m probeEnergy broadening disorderStrength hbar pMax
    hvelocity hbroadening hdisorder hpMax hcenterR hcenterA
  exact ⟨(eq_inv_mul_iff_mul_eq₀ hgap).2 h.1, (eq_inv_mul_iff_mul_eq₀ hgap).2 h.2⟩

/-- Reconstruct the two diagonal Pauli coefficients of the finite-cutoff crossed current
from the independent isotropic `K0` and traceless `K2` radial integrals.
Both coefficients inherit the existing physical momentum measure exactly once.

This inverts the integrated sum/difference identity without taking a cutoff or
broadening limit; no `X` or `Psi` diagram has been evaluated. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_diagonal_harmonic_integrals
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let moments := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    (jxx = (moments.isotropic + moments.anisotropic) / 2) ∧
      (jyy = (moments.isotropic - moments.anisotropic) / 2) := by
  obtain ⟨_hi0, _hi2⟩ := intervalIntegrable_gaussianCrossed_diagonal_harmonics
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have h :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  dsimp only at h ⊢
  dsimp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments] at ⊢
  constructor
  · linear_combination (1 / 2 : ℂ) * h.1 + (1 / 2 : ℂ) * h.2
  · linear_combination (1 / 2 : ℂ) * h.1 - (1 / 2 : ℂ) * h.2


/-- The antisymmetric source-scalar/diagonal-current minor needed in the
crossed X and Psi Hall amplitudes uses only the two K1 first-harmonic
scalar-current moments, the isotropic K0 moment, the traceless K2 moment,
and the independent transverse K0 current. The source-y diagonal channel
is (K0 - K2)/2; there are no additional Fourier measures or regulator limits. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_scalar_diagonal_minor_eq_harmonic_moments
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let moments := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
      v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    let transverse :=
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        0 v m probeEnergy broadening disorderStrength hbar pMax radius *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        1 v m probeEnergy broadening disorderStrength hbar pMax radius *
      transverse =
      moments.firstX * ((moments.isotropic - moments.anisotropic) / 2) -
        moments.firstY * transverse := by
  intro moments transverse
  have hi := intervalIntegrable_gaussianCrossed_first_harmonics
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have _hx := hi.1
  have _hy := hi.2.1
  have _hzx := hi.2.2.1
  have _hzy := hi.2.2.2
  have hfirst :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_first_harmonic_channels
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hdiag :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_diagonal_harmonic_integrals
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  rw [hfirst.1, hfirst.2.1, hdiag.2]
  rfl


end

end QuantumTheory.Models.MassiveDirac
