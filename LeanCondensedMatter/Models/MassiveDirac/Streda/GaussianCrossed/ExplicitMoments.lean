import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpaceIntegral

set_option linter.style.header false

/-!
# Explicit harmonic moments of the Gaussian-crossed Hall traces

Pointwise antisymmetric X and Psi radial trace tensors reduce to their
finite-cutoff K0/K1/K2 Fourier-moment channels. The preceding
`GaussianCrossedRealSpaceIntegral` module owns the rotation, angular projection,
and regulated position-space integral boundaries; this module specializes
the resulting antisymmetric trace tensors to explicit harmonic moments.

The physical Fourier momentum measure remains inside its original current and
Green blocks. No final real-space integral, conductivity value, or regulator
limit is evaluated here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- Regulated K0 Fourier radial moment with one physical momentum measure. -/
private noncomputable def gaussianCrossedZerothRadialMoment
    (hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) (f : ℝ → ℂ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      (p : ℂ) * (polarFourierAngularKernel 0 (p * radius / hbar) * f p)

/-- Regulated second radial moment of the K0-K2 Fourier channel. -/
private noncomputable def gaussianCrossedZerothSubSecondRadialMoment
    (hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) (f : ℝ → ℂ) : ℂ :=
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    ∫ p in (0 : ℝ)..pMax,
      (p : ℂ) ^ 2 *
        ((polarFourierAngularKernel 0 (p * radius / hbar) -
          polarFourierAngularKernel 2 (p * radius / hbar)) * f p)

/-- Explicit finite-regulator X Fourier-moment radial amplitude. Each
moment retains its own physical momentum-measure factor; no cutoff or
broadening limit is taken. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedXFourierMomentKernel
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
     v m probeEnergy broadening disorderStrength hbar pMax
  let advanced := fun p : ℝ =>
     finiteCutoffContinuumBornDysonRadialPauliData
       .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := fun p : ℝ =>
     finiteCutoffContinuumBornDysonRadialPauliData
       .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let currentMoments := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
    v m probeEnergy broadening disorderStrength hbar pMax radius
  let isotropic := currentMoments.isotropic
  let anisotropic := currentMoments.anisotropic
  let firstX := currentMoments.firstX
  let firstY := currentMoments.firstY
  let moment := gaussianCrossedZerothSubSecondRadialMoment hbar pMax radius
  let zX := moment (fun p => ((retarded p).x * (advanced p).z + (advanced p).x * (retarded p).z) * factor)
  let zY := moment (fun p => (-Complex.I * ((advanced p).scalar * (retarded p).x - (retarded p).scalar * (advanced p).x)) * factor)
  let first := Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2
  let greenBR := fun p : ℝ =>
     finiteCutoffContinuumBornDysonPauliCoefficient .x
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let greenBA := fun p : ℝ =>
     finiteCutoffContinuumBornDysonPauliCoefficient .x
       .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let greenDR := fun p : ℝ =>
     finiteCutoffContinuumBornDysonPauliCoefficient .z
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let greenDA := fun p : ℝ =>
     finiteCutoffContinuumBornDysonPauliCoefficient .z
       .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
  let greenFirst := Complex.I * ((((-radius) / hbar : ℝ) : ℂ)) / 2
  let greenSecondMoment := gaussianCrossedZerothSubSecondRadialMoment hbar pMax (-radius)
  let greenZerothMoment := gaussianCrossedZerothRadialMoment hbar pMax (-radius)
  let greenScalarR := greenZerothMoment (fun p =>
     finiteCutoffContinuumBornDysonScalarCoefficient
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let greenScalarA := greenZerothMoment (fun p =>
     finiteCutoffContinuumBornDysonScalarCoefficient
       .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let greenZR := greenZerothMoment (fun p =>
     finiteCutoffContinuumBornDysonPauliCoefficient .z
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let greenZA := greenZerothMoment (fun p =>
     finiteCutoffContinuumBornDysonPauliCoefficient .z
       .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let transverseX := currentMoments.transverse
  let diagonalY := (isotropic - anisotropic) / 2
  let greenXZ := greenFirst *
     (greenSecondMoment greenBR * greenZerothMoment greenDA -
       greenZerothMoment greenDR * greenSecondMoment greenBA)
  let greenScalarX := greenFirst *
     (greenScalarA * greenSecondMoment greenBR - greenScalarR * greenSecondMoment greenBA)
  2 * Complex.I *
    ((firstX * diagonalY - firstY * transverseX) *
        greenXZ +
      (greenScalarR * greenZA - greenScalarA * greenZR) *
        ((isotropic ^ 2 - anisotropic ^ 2) / 4 + transverseX ^ 2) +
      greenScalarX * (first * (diagonalY * zX - transverseX * zY)))

/-- Explicit finite-regulator Psi Fourier-moment radial amplitude. Each
moment retains its own physical momentum-measure factor; no cutoff or
broadening limit is taken. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedPsiFourierMomentKernel
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  let currentMoments := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
    v m probeEnergy broadening disorderStrength hbar pMax radius
  let isotropic := currentMoments.isotropic
  let anisotropic := currentMoments.anisotropic
  let firstX := currentMoments.firstX
  let firstY := currentMoments.firstY
  let greenFirst := Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2
  let greenSecondMoment := gaussianCrossedZerothSubSecondRadialMoment hbar pMax radius (fun p =>
     finiteCutoffContinuumBornDysonPauliCoefficient .x
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let greenScalar := gaussianCrossedZerothRadialMoment hbar pMax radius (fun p =>
     finiteCutoffContinuumBornDysonScalarCoefficient
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let greenZ := gaussianCrossedZerothRadialMoment hbar pMax radius (fun p =>
     finiteCutoffContinuumBornDysonPauliCoefficient .z
       .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let transverse := currentMoments.transverse
  let minor := (greenFirst * greenSecondMoment) *
     (firstX * ((isotropic - anisotropic) / 2) - firstY * transverse) -
     greenScalar * (transverse ^ 2 + (isotropic ^ 2 - anisotropic ^ 2) / 4)
  ((-8 * (greenZ.re * minor.im + greenZ.im * minor.re) : ℝ) : ℂ)

/-- The finite-regulator X antisymmetric radial trace in explicit K0/K1/K2 moments.
No radial integration or regulator limit is asserted. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_explicit_k0_k1_k2_moments
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .x v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .x v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2 =
      finiteCutoffContinuumBornDysonGaussianCrossedXFourierMomentKernel
        v m probeEnergy broadening disorderStrength hbar pMax radius := by
  unfold finiteCutoffContinuumBornDysonGaussianCrossedXFourierMomentKernel
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_transverse_minors
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  have hs :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_scalar_diagonal_minor_eq_harmonic_moments
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hz :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_z_minor_eq_k0_sub_k2
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hdiag :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_diagonal_harmonic_integrals
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient] at hs hz hdiag
  dsimp only [finiteCutoffContinuumBornDysonRadialPauliData] at hz ⊢
  rw [hs, hz]
  rw [hdiag.1, hdiag.2]
  have hxz :=
    finiteCutoffContinuumBornDysonRadialGreen_ra_xz_minor_eq_harmonic_moments
      v m probeEnergy broadening disorderStrength hbar pMax (-radius)
      hbroadening hdisorder hpMax
  have hsx :=
    finiteCutoffContinuumBornDysonRadialGreen_ra_scalar_x_minor_eq_k0_sub_k2
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient,
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient] at hxz hsx
  dsimp only [gaussianCrossedZerothRadialMoment,
    gaussianCrossedZerothSubSecondRadialMoment] at ⊢
  rw [hxz, hsx]
  have hscalar (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_radialKernel_integral
      side v m probeEnergy broadening disorderStrength hbar pMax (-radius)
      hbroadening hdisorder hpMax
  have hz (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      .z side v m probeEnergy broadening disorderStrength hbar pMax (-radius)
      hbroadening hdisorder hpMax
  have hux :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient,
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient] at hscalar hz hux
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenScalarKernel,
    finiteCutoffContinuumBornDysonRadialPauliData] at hscalar
  dsimp only [finiteCutoffContinuumBornDysonRadialGreenPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData] at hz
  dsimp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel] at hux
  simp only [ite_true] at hux
  dsimp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments,
    gaussianCrossedZerothRadialMoment, gaussianCrossedZerothSubSecondRadialMoment] at ⊢
  rw [hscalar .retarded, hscalar .advanced, hz .retarded, hz .advanced, hux]
  ring


/-- The conjugate-symmetric part of the Psi Pauli triple is a real scalar.
The right-hand side is resolved into the real and imaginary Pauli minor
channels, ready for radial scalar-kernel analysis. -/
private theorem psi_conjugate_triple_half_eq_real_channels (z q : ℂ) :
    (8 * Complex.I * z * q +
        (starRingEnd ℂ) (8 * Complex.I * z * q)) / 2 =
      ((-8 * (z.re * q.im + z.im * q.re) : ℝ) : ℂ) := by
  apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).2
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.neg_re]
    ring
  · simp [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.neg_im]

/-- The regulated Psi antisymmetric radial trace expressed through real and imaginary minor channels. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_real_minor
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2 =
      let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
         0 v m probeEnergy broadening disorderStrength hbar pMax radius
      let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
         1 v m probeEnergy broadening disorderStrength hbar pMax radius
      let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
         .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
      let a := InternalSpace.pauliScalarCoefficient Jx
      let b := InternalSpace.pauliScalarCoefficient GR
      let c := InternalSpace.pauliScalarCoefficient Jy
      let gx := InternalSpace.pauliVectorCoefficient GR .x
      let gz := InternalSpace.pauliVectorCoefficient GR .z
      let u := InternalSpace.pauliVectorCoefficient Jx
      let w := InternalSpace.pauliVectorCoefficient Jy
      let minor := gx * (a * w .y - c * u .y) -
        b * ((u .y) ^ 2 + u .x * w .y)
      ((-8 * (gz.re * minor.im + gz.im * minor.re) : ℝ) : ℂ) := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_transverse_minors
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  dsimp only
  rw [psi_conjugate_triple_half_eq_real_channels]

private def psiRealMinorChannels (z q : ℂ) : ℂ :=
  ((-8 * (z.re * q.im + z.im * q.re) : ℝ) : ℂ)

/-- Substitute the scalar and diagonal current moments before evaluating the real minor. -/
private theorem psi_minor_eq_of_moments
    (B X S T U W b x f g i a t : ℂ)
    (hb : B = b) (hx : X = x)
    (hs : S = f * ((i - a) / 2) - g * T)
    (hu : U = (i + a) / 2) (hw : W = (i - a) / 2) (ht : T = t) :
    X * S - B * (T ^ 2 + U * W) =
      x * (f * ((i - a) / 2) - g * t) -
        b * (t ^ 2 + (i ^ 2 - a ^ 2) / 4) := by
  rw [hb, hx, hs, hu, hw, ht]
  ring

/-- The finite-regulator Psi antisymmetric radial trace in explicit K0/K1/K2 moments.
No radial integration or regulator limit is asserted. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_explicit_k0_k1_k2_moments
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2 =
      finiteCutoffContinuumBornDysonGaussianCrossedPsiFourierMomentKernel
        v m probeEnergy broadening disorderStrength hbar pMax radius := by
  let moments := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentFourierMoments
    v m probeEnergy broadening disorderStrength hbar pMax radius
  let S := fun source => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
    source v m probeEnergy broadening disorderStrength hbar pMax radius
  let J := fun axis source => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
    axis source v m probeEnergy broadening disorderStrength hbar pMax radius
  let B := finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
    .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
  let G := fun axis => finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
    axis .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
  let b := gaussianCrossedZerothRadialMoment hbar pMax radius (fun p =>
    finiteCutoffContinuumBornDysonScalarCoefficient
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let z := gaussianCrossedZerothRadialMoment hbar pMax radius (fun p =>
    finiteCutoffContinuumBornDysonPauliCoefficient .z
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  let x := (Complex.I * (((radius / hbar : ℝ) : ℂ)) / 2) *
    gaussianCrossedZerothSubSecondRadialMoment hbar pMax radius (fun p =>
      finiteCutoffContinuumBornDysonPauliCoefficient .x
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)
  have hb : B = b :=
    finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_radialKernel_integral
      .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hz : G .z = z :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      .z .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have ht : J .y 0 = moments.transverse := by
    exact finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
      .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hx : G .x = x := by
    simpa only [G, x, gaussianCrossedZerothSubSecondRadialMoment, neg_neg, mul_assoc] using
      (finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_negRadius_eq_k0_sub_k2
        .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
        hbroadening hdisorder hpMax)
  have hs : S 0 * J .y 1 - S 1 * J .y 0 =
      moments.firstX * ((moments.isotropic - moments.anisotropic) / 2) -
        moments.firstY * J .y 0 :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrent_scalar_diagonal_minor_eq_harmonic_moments
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have hd : (J .x 0 = (moments.isotropic + moments.anisotropic) / 2) ∧
      (J .y 1 = (moments.isotropic - moments.anisotropic) / 2) :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_diagonal_harmonic_integrals
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_real_minor
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  change psiRealMinorChannels (G .z)
      (G .x * (S 0 * J .y 1 - S 1 * J .y 0) -
        B * ((J .y 0) ^ 2 + J .x 0 * J .y 1)) =
    psiRealMinorChannels z
      (x * (moments.firstX * ((moments.isotropic - moments.anisotropic) / 2) -
        moments.firstY * moments.transverse) -
        b * (moments.transverse ^ 2 + (moments.isotropic ^ 2 - moments.anisotropic ^ 2) / 4))
  exact congrArg₂ psiRealMinorChannels hz
    (psi_minor_eq_of_moments B (G .x) (S 0 * J .y 1 - S 1 * J .y 0)
      (J .y 0) (J .x 0) (J .y 1) b x moments.firstX moments.firstY
      moments.isotropic moments.anisotropic moments.transverse hb hx hs hd.1 hd.2 ht)


end

end QuantumTheory.Models.MassiveDirac
