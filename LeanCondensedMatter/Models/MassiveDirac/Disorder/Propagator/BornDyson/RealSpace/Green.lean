import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.RadialGreen
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation

set_option linter.style.header false

/-!
# Two-dimensional real-space Born-Dyson Green function

The finite-cutoff, finite-broadening Born-Dyson Green matrix is transformed entrywise by the
generic two-dimensional physical-momentum polar Fourier transform, with measure
`d²p / (2πℏ)²` already included in every real-space Green block.

The model-independent constant, first, and second angular-harmonic kernels support an
arbitrary polar real-space point. The radial-axis identity identifies this two-dimensional
representation with the one-dimensional Green matrix defined upstream in
`Disorder.Propagator.BornDyson.RealSpace.RadialGreen`. The massive-Dirac Green matrix has vanishing
second-harmonic coefficients, and its first-sine channel vanishes on the radial axis.
The entrywise Fourier reduction reuses one finite Fourier decomposition.

No crossed-diagram topology, current vertex, real-space integration, cutoff removal, or
conductivity normalization is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

open InternalSpace

open AngularHarmonics

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- Finite-cutoff finite-`η` real-space Born-Dyson Green matrix. -/
noncomputable def finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (r : Fin 2 → ℝ) : InternalSpace.PauliMatrix :=
  fun i j =>
    finiteCutoffMomentumPolarInverseFourier hbar pMax
      (fun p θ =>
        finiteCutoffContinuumBornDysonGreenMatrix
          side v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax i j)
      r

/-- The finite-broadening Born-Dyson Green *momentum* matrix is spinor covariant.
This is pointwise in radial momentum and precedes any Fourier integration.
The radial-axis reference is the same regulated Green matrix at momentum `(p, 0)`. -/
theorem finiteCutoffContinuumBornDysonGreenMatrix_polar_spinRotation
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax p angle : ℝ) [NeZero hbar] :
    finiteCutoffContinuumBornDysonGreenMatrix
        side v m (p * Real.cos angle) (p * Real.sin angle)
        probeEnergy broadening disorderStrength hbar pMax =
      inPlaneSpinRotation angle *
        finiteCutoffContinuumBornDysonGreenMatrix
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax *
        inPlaneSpinRotation (-angle) := by
  let data := finiteCutoffContinuumBornDysonRadialPauliData
    side v m p probeEnergy broadening disorderStrength hbar pMax
  have hpolar (θ : ℝ) :
      finiteCutoffContinuumBornDysonGreenMatrix
          side v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax =
        polarPauliMatrix data.scalar data.x data.z θ := by
    simpa [data, finiteCutoffContinuumBornDysonRadialPauliData] using
      (finiteCutoffContinuumBornDysonGreenMatrix_polar_eq
        side v m p θ probeEnergy broadening disorderStrength hbar pMax)
  have haxis :
      finiteCutoffContinuumBornDysonGreenMatrix
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax =
        polarPauliMatrix data.scalar data.x data.z 0 := by
    simpa using hpolar 0
  rw [hpolar angle, haxis]
  exact polarPauliMatrix_eq_spinRotation data.scalar data.x data.z angle

/-- Finite-cutoff angular Green entry kernel at an arbitrary polar real-space point.
The constant Pauli channels carry `K0`; the in-plane Pauli vector rotates as
`(cos angle, sin angle)` in the first Fourier harmonic `K1`. The physical
momentum measure is attached by the Fourier integral, not by this kernel. -/
noncomputable def finiteCutoffContinuumBornDysonAngularGreenEntryKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius angle p : ℝ)
    (i j : Fin 2) : ℂ :=
  let data := finiteCutoffContinuumBornDysonRadialPauliData
    side v m p probeEnergy broadening disorderStrength hbar pMax
  (p : ℂ) *
    (polarFourierAngularKernel 0 (p * radius / hbar) *
        (data.scalar • (1 : InternalSpace.PauliMatrix) + data.z • InternalSpace.pauliZ) i j +
      polarFourierAngularKernel 1 (p * radius / hbar) *
        (((Real.cos angle : ℝ) : ℂ) * (data.x • InternalSpace.pauliX) i j +
          (((Real.sin angle : ℝ) : ℂ)) * (data.x • InternalSpace.pauliY) i j))

/-- The actual full-angle finite-cutoff Born-Dyson Green momentum kernel
is the spinor conjugate of its radial-axis Pauli K0/K1 kernel. The
physical momentum factor and radial Fourier coefficients remain unchanged.
The equality is **pointwise in radial momentum**, prior to any integration. -/
theorem finiteCutoffContinuumBornDysonAngularGreenEntryKernel_eq_spinRotation
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius angle p : ℝ) :
    let a := finiteCutoffContinuumBornDysonScalarCoefficient
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let b := finiteCutoffContinuumBornDysonPauliCoefficient .x
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let d := finiteCutoffContinuumBornDysonPauliCoefficient .z
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
    let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
    let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
    (fun i j : Fin 2 =>
      finiteCutoffContinuumBornDysonAngularGreenEntryKernel
        side v m probeEnergy broadening disorderStrength hbar pMax
        radius angle p i j) =
      inPlaneSpinRotation angle *
        ((p : ℂ) • polarPauliMatrix (k0 * a) (k1 * b) (k0 * d) 0) *
        inPlaneSpinRotation (-angle) := by
  dsimp only
  rw [mul_smul_comm, smul_mul_assoc, ← polarPauliMatrix_eq_spinRotation]
  ext i j
  simp only [finiteCutoffContinuumBornDysonAngularGreenEntryKernel,
    finiteCutoffContinuumBornDysonRadialPauliData, polarPauliMatrix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- At an arbitrary real-space polar angle, the massive-Dirac Born-Dyson
Green matrix reduces entrywise to the canonical `K0`/`K1` channels.
This is the full-angle counterpart of the existing radial-axis identity
and does not assume an SO(2) rotation law. -/
private theorem realSpaceGreen_polar
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius angle : ℝ)
    (i j : Fin 2) :
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) i j =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        polarIntegral pMax fun p =>
          finiteCutoffContinuumBornDysonAngularGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius angle p i j := by
  let data := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRadialPauliData
      side v m p probeEnergy broadening disorderStrength hbar pMax
  let harmonics : ℝ → (ℤ →₀ InternalSpace.PauliMatrix) := fun p =>
    Finsupp.ofQuadratic ((data p).scalar • (1 : InternalSpace.PauliMatrix) + (data p).z • InternalSpace.pauliZ)
      ![(data p).x • InternalSpace.pauliX, 0]
      ![(data p).x • InternalSpace.pauliY, 0]
  let entryHarmonics (i j : Fin 2) (p : ℝ) :=
    (harmonics p).mapRange (Matrix.entryLinearMap ℂ ℂ i j) (map_zero (Matrix.entryLinearMap ℂ ℂ i j))
  have hfield (p θ : ℝ) :
      finiteCutoffContinuumBornDysonGreenMatrix
          side v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax =
        (harmonics p).fourierSum AngularHarmonics.quadraticModes θ := by
    rw [finiteCutoffContinuumBornDysonGreenMatrix_polar_eq]
    simp [harmonics, data, finiteCutoffContinuumBornDysonRadialPauliData,
      Finsupp.fourierSum_quadratic, polarPauliMatrix]
    module
  have hentry (i j : Fin 2) (p θ : ℝ) :
      finiteCutoffContinuumBornDysonGreenMatrix
          side v m (p * Real.cos θ) (p * Real.sin θ)
          probeEnergy broadening disorderStrength hbar pMax i j =
        (entryHarmonics i j p).fourierSum AngularHarmonics.quadraticModes θ := by
    simpa only [entryHarmonics, Finsupp.fourierSum_mapRange,
      Matrix.entryLinearMap_apply] using congrArg (fun M : InternalSpace.PauliMatrix => M i j) (hfield p θ)
  change
    finiteCutoffMomentumPolarInverseFourier hbar pMax
        (fun p θ =>
          finiteCutoffContinuumBornDysonGreenMatrix
            side v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax i j)
        (polarPoint2D radius angle) = _
  simp_rw [hentry i j]
  simpa [finiteCutoffContinuumBornDysonAngularGreenEntryKernel, polarFourierSum_quadratic,
    entryHarmonics, Finsupp.cosMode_mapRange, Finsupp.sinMode_mapRange, Finsupp.mapRange_apply, harmonics, data,
    finiteCutoffContinuumBornDysonRadialPauliData, Matrix.zero_apply,
    smul_eq_mul] using
    (finiteCutoffMomentumPolarInverseFourier_polarPoint2D_harmonics_extended AngularHarmonics.quadraticModes
      hbar pMax radius angle (entryHarmonics i j))

/-- The angular kernel gives the actual integral for every integrable entry. -/
theorem finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_angularKernel_integral
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius angle : ℝ)
    (i j : Fin 2)
    (hi : IntervalIntegrable (fun p => finiteCutoffContinuumBornDysonAngularGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius angle p i j)
      MeasureTheory.volume 0 pMax) :
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) i j =
      (momentumMeasurePrefactor hbar : ℂ) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonAngularGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius angle p i j := by
  rw [realSpaceGreen_polar, polarIntegral_eq_integral hi]

/-- The radial-axis Green matrix follows by setting the polar angle to zero in the
full-angle Fourier representation, using the same K0/K1 entry kernels. -/
theorem finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_radialAxis_eq
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius 0) =
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax radius := by
  ext i j
  rw [realSpaceGreen_polar,
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix]
  apply congrArg (fun f => (momentumMeasurePrefactor hbar : ℂ) * polarIntegral pMax f)
  funext p
  fin_cases i <;> fin_cases j <;>
    simp [finiteCutoffContinuumBornDysonAngularGreenEntryKernel,
      finiteCutoffContinuumBornDysonRadialGreenEntryKernel,
      finiteCutoffContinuumBornDysonRadialPauliData,
      InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ, InternalSpace.pauliX, InternalSpace.pauliY,
      InternalSpace.pauliZ, sub_eq_add_neg]

/-- The finite-cutoff Born-Dyson Green matrix is the SO(2) spinor conjugate
of its canonical one-dimensional radial Green matrix. This follows from
the full-angle K0/K1 Fourier kernels without extra physical assumptions
or regulator limits. -/
theorem finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius angle : ℝ) :
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) =
      inPlaneSpinRotation angle *
        finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
          side v m probeEnergy broadening disorderStrength hbar pMax radius *
        inPlaneSpinRotation (-angle) := by
  rw [← finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_radialAxis_eq]
  let base : ℝ → InternalSpace.PauliMatrix := fun p =>
    let data := finiteCutoffContinuumBornDysonRadialPauliData
      side v m p probeEnergy broadening disorderStrength hbar pMax
    let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
    let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
    (p : ℂ) • polarPauliMatrix (k0 * data.scalar) (k1 * data.x) (k0 * data.z) 0
  let angular : ℝ → ℝ → InternalSpace.PauliMatrix := fun θ p =>
    fun i j =>
      finiteCutoffContinuumBornDysonAngularGreenEntryKernel
        side v m probeEnergy broadening disorderStrength hbar pMax
        radius θ p i j
  have hpoint (θ p : ℝ) :
      angular θ p =
        inPlaneSpinRotation θ * base p * inPlaneSpinRotation (-θ) :=
    finiteCutoffContinuumBornDysonAngularGreenEntryKernel_eq_spinRotation
      side v m probeEnergy broadening disorderStrength hbar pMax radius θ p
  have hU0 : inPlaneSpinRotation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inPlaneSpinRotation]
  have hpoint0 (p : ℝ) : angular 0 p = base p := by
    simpa only [neg_zero, hU0, one_mul, mul_one] using hpoint 0 p
  ext i j
  rw [realSpaceGreen_polar,
    inPlaneSpinRotation_conjugate_apply,
    realSpaceGreen_polar]
  change (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
      (polarIntegral pMax fun p => angular angle p i j) =
    inPlaneSpinRotation angle i i *
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        polarIntegral pMax fun p => angular 0 p i j) *
      inPlaneSpinRotation (-angle) j j
  have hentry (p : ℝ) :
      angular angle p i j = inPlaneSpinRotation angle i i * angular 0 p i j *
        inPlaneSpinRotation (-angle) j j := by
    have h := congrArg (fun M : InternalSpace.PauliMatrix => M i j) (hpoint angle p)
    rw [inPlaneSpinRotation_conjugate_apply, ← hpoint0 p] at h
    exact h
  simp_rw [hentry]
  rw [polarIntegral_mul_const, polarIntegral_const_mul]
  ring

end

end QuantumTheory.Models.MassiveDirac
