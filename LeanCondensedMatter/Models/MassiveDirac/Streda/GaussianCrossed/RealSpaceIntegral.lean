import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Topology.Instances.Matrix
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RadialTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Finite-radius real-space integration of Gaussian crossed Hall kernels

This module lifts the finite-cutoff finite-broadening crossed trace kernel to the real-space integral
appearing before the closed `X` / `Psi` evaluations. The two-dimensional position integral is kept in
polar form with an explicit finite radial cutoff,

```text
∫ d²r K(r) = ∫₀^{rMax} ρ dρ ∫₀^{2π} dφ K(ρ cos φ, ρ sin φ).
```

A separate weighted boundary multiplies this integral by the two scalar Gaussian disorder
correlators carried by a crossed diagram. In the repository normalization each correlator contributes
one factor of `disorderStrength`, so the crossed pair contributes `disorderStrength²`. This is the
finite-regulator counterpart of the squared disorder factor in Ado et al., EPL 111, 37004 (2015),
Eq. (13), before restoring the remaining physical conductivity normalization. The Fourier blocks
upstream already include the physical momentum measure `d²p / (2πℏ)²`, so downstream conductivity
normalization must not attach `momentumMeasurePrefactor hbar` a second time. In the massive-Dirac
normalization API the remaining scalar boundary is therefore the trace-only
`bastinStredaTraceConductivityPrefactor`, not the combined trace-and-momentum normalization, which would attach a
second momentum measure.

Explicit K0/K1/K2 reductions of the resulting X/Psi antisymmetric radial traces are
owned separately by `GaussianCrossedExplicitMoments`.
No infinite-radius limit, momentum-cutoff removal, zero-broadening or weak-disorder limit,
Bessel-function reduction, or closed crossed conductivity is claimed here.
-/

namespace QuantumTheory.Models.MassiveDirac

open InternalSpace

open AngularHarmonics
open scoped Matrix

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

open MeasureTheory
open scoped Interval

/-- The crossed trace of continuous Green and current blocks is continuous in displacement. -/
theorem continuous_crossedTrace (diagram : GaussianCrossedDiagram)
    (G : SpectralSide → (Fin 2 → ℝ) → InternalSpace.PauliMatrix)
    (J : Fin 2 → (Fin 2 → ℝ) → InternalSpace.PauliMatrix)
    (hG : ∀ side, Continuous (G side)) (hJ : ∀ source, Continuous (J source)) :
    Continuous (gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced) J) := by
  have hRn := (hG .retarded).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  have hAn := (hG .advanced).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r)
  cases diagram with
  | x =>
    exact ((((hJ 0).matrix_mul hRn).matrix_mul (hJ 1)).matrix_mul hAn).matrix_trace
  | psi =>
    have h := ((((hJ 0).matrix_mul hRn).matrix_mul (hG .retarded)).matrix_mul
      ((hJ 1).comp (continuous_neg : Continuous fun r : Fin 2 → ℝ => -r))).matrix_trace
    exact h.add (Complex.continuous_conj.comp h)

/-- A regulated Born–Dyson Green matrix at finite momentum cutoff is continuous in displacement. -/
theorem continuous_bornDysonRealSpaceGreen
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax) := by
  apply continuous_matrix
  intro i j
  let f (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax i j
  change Continuous (finiteCutoffMomentumPolarInverseFourier hbar pMax (fun p θ => f (polarPoint2D p θ)))
  exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax f
    ((continuous_finiteCutoffContinuumBornDysonGreenMatrix side v m μ η g hbar pMax hη hg hpMax).matrix_elem i j)

/-- An ordered finite-cutoff current Fourier block is continuous in displacement. -/
theorem continuous_finiteCutoffContinuumBornDysonFourierVertex
    (side : SpectralSide) (V : InternalSpace.PauliMatrix) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonFourierVertex side V v m μ η g hbar pMax) := by
  let f (s : SpectralSide) (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p 0) (p 1) μ η g hbar pMax
  have hf (s : SpectralSide) : Continuous (f s) :=
    continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m μ η g hbar pMax hη hg hpMax
  have hv : Continuous (fun p => f side p * V * f side.opposite p) :=
    ((hf side).matrix_mul continuous_const).matrix_mul (hf side.opposite)
  apply continuous_matrix
  intro i j
  let fᵥ (p : Fin 2 → ℝ) := (f side p * V * f side.opposite p) i j
  change Continuous (finiteCutoffMomentumPolarInverseFourier hbar pMax (fun p θ => fᵥ (polarPoint2D p θ)))
  exact continuous_finiteCutoffMomentumPolarInverseFourier hbar pMax hpMax fᵥ (hv.matrix_elem i j)

/-- The massive-Dirac crossed trace is continuous in Cartesian displacement
at finite momentum cutoff and nonzero broadening. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g hbar pMax) := by
  let G (side : SpectralSide) :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix side v m μ η g hbar pMax
  let V (source : Fin 2) : InternalSpace.PauliMatrix :=
    finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m μ η g hbar pMax • inPlanePauli source
  let J (source : Fin 2) :=
    finiteCutoffContinuumBornDysonFourierVertex .advanced (V source) v m μ η g hbar pMax
  change Continuous (gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced) J)
  exact continuous_crossedTrace diagram G J
    (fun side => continuous_bornDysonRealSpaceGreen side v m μ η g hbar pMax hη hg hpMax)
    (fun source => continuous_finiteCutoffContinuumBornDysonFourierVertex .advanced (V source)
      v m μ η g hbar pMax hη hg hpMax)

private theorem intervalIntegrable_crossed_angle
    (diagram : GaussianCrossedDiagram) (v m μ η g ℏ P r : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun θ => (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g ℏ P
        (polarPoint2D r θ)) volume 0 (2 * Real.pi) :=
  ((continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g ℏ P
    hη hg hP).comp (continuous_polarPoint2D continuous_const continuous_id) |>.const_mul _).intervalIntegrable _ _

private theorem intervalIntegrable_crossed_radius
    (diagram : GaussianCrossedDiagram) (v m μ η g ℏ P R : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi, (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g ℏ P
        (polarPoint2D r θ)) volume 0 R := by
  have hc := continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    diagram v m μ η g ℏ P hη hg hP
  apply Continuous.intervalIntegrable
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (hc.comp (continuous_polarPoint2D continuous_fst continuous_snd))

/-- Finite-radius integral of the model-specific finite-cutoff finite-`η` Gaussian crossed trace
kernel. This is the regulated real-space integral underlying Ado et al. Eq. (13), before the two
crossed disorder correlators and the physical conductivity normalization are attached. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (_hbroadening : broadening ≠ 0) (_hdisorder : 0 ≤ disorderStrength) (_hpMax : 0 ≤ pMax) : ℂ :=
  ∫ radius in (0 : ℝ)..rMax,
    ∫ angle in (0 : ℝ)..(2 * Real.pi),
      (radius : ℂ) * finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax (polarPoint2D radius angle)

/-- Source-pair-indexed radial X/Psi trace tensor. The existing radial trace
uses only the `xy` entry; the angular average also requires the `yx` entry.
The two Green functions and both real-space current blocks are the canonical
finite-cutoff Born-Dyson objects, with no new normalization. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  gaussianCrossedTraceTensor diagram
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun source ρ =>
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock source
        v m probeEnergy broadening disorderStrength hbar pMax ρ)
    radius

/-- The physically relevant antisymmetric radial source tensor reduces,
without regulator assumptions, to one X trace of a difference or one Psi
trace-difference amplitude plus its Hermitian-conjugate partner. This is the
exact remaining matrix algebra to be evaluated after angular projection. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_antisymmetric_eq
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) :
    let greenR : ℝ → InternalSpace.PauliMatrix := fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ
    let greenA : ℝ → InternalSpace.PauliMatrix := fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ
    let current : Fin 2 → ℝ → InternalSpace.PauliMatrix := fun source ρ =>
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax ρ
    finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        diagram v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        diagram v m probeEnergy broadening disorderStrength hbar pMax radius 1 0 =
      match diagram with
      | .x =>
          Matrix.trace
            ((current 0 radius * greenR (-radius) * current 1 radius -
                current 1 radius * greenR (-radius) * current 0 radius) *
              greenA (-radius))
      | .psi =>
          let amplitude := Matrix.trace
            (current 0 radius * greenR (-radius) * greenR radius * current 1 (-radius) -
              current 1 radius * greenR (-radius) * greenR radius * current 0 (-radius))
          amplitude + (starRingEnd ℂ) amplitude := by
  intro greenR greenA current
  exact gaussianCrossedTraceTensor_sub_transpose diagram greenR greenA current radius 0 1

/-- Using the integrated transverse current relation, the antisymmetric
X radial trace factors into three independent products of Pauli minors.
Unlike the preceding xz-plane formula, the redundant source-y x component
does not appear. This is at finite broadening and momentum cutoff. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_transverse_minors
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      1 v m probeEnergy broadening disorderStrength hbar pMax radius
    let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    let GA := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .advanced v m probeEnergy broadening disorderStrength hbar pMax (-radius)
    let a := InternalSpace.pauliScalarCoefficient Jx
    let b := InternalSpace.pauliScalarCoefficient GR
    let c := InternalSpace.pauliScalarCoefficient Jy
    let d := InternalSpace.pauliScalarCoefficient GA
    let u := InternalSpace.pauliVectorCoefficient Jx
    let vr := InternalSpace.pauliVectorCoefficient GR
    let w := InternalSpace.pauliVectorCoefficient Jy
    let va := InternalSpace.pauliVectorCoefficient GA
    finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .x v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .x v m probeEnergy broadening disorderStrength hbar pMax radius 1 0 =
      4 * Complex.I *
        ((a * w .y - c * u .y) * (vr .x * va .z - vr .z * va .x) +
          (b * va .z - d * vr .z) * (w .y * u .x + (u .y) ^ 2) +
          (d * vr .x - b * va .x) * (w .y * u .z - u .y * w .z)) := by
  have hxy :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_y_zero_eq_neg_x_one
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have htrans :
      InternalSpace.pauliVectorCoefficient
          (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            1 v m probeEnergy broadening disorderStrength hbar pMax radius) .x =
        -InternalSpace.pauliVectorCoefficient
          (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            0 v m probeEnergy broadening disorderStrength hbar pMax radius) .y := by
    change
      InternalSpace.pauliVectorCoefficient
          (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            0 v m probeEnergy broadening disorderStrength hbar pMax radius) .y =
        -InternalSpace.pauliVectorCoefficient
          (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            1 v m probeEnergy broadening disorderStrength hbar pMax radius) .x at hxy
    rw [hxy, neg_neg]
  have hret_y :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_y_eq_zero
      .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
  have hadv_y :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_y_eq_zero
      .advanced v m probeEnergy broadening disorderStrength hbar pMax (-radius)
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_antisymmetric_eq
    .x v m probeEnergy broadening disorderStrength hbar pMax radius]
  dsimp only
  rw [Matrix.sub_mul, Matrix.trace_sub]
  exact InternalSpace.trace_four_antisymmetric_eq_xz_plane_transverse_minors
    _ _ _ _ hret_y hadv_y htrans

/-- The finite-regulator Psi antisymmetric amplitude has only independent
transverse crossed-current channels. The exact source symmetry eliminates the
source-y Pauli-x coefficient. Its conjugate partner remains explicit; no Psi
vanishing or regulator limit is inferred. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_transverse_minors
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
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
    let amplitude := 8 * Complex.I * gz *
      (gx * (a * w .y - c * u .y) -
        b * ((u .y) ^ 2 + u .x * w .y))
    finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        .psi v m probeEnergy broadening disorderStrength hbar pMax radius 1 0 =
      amplitude + (starRingEnd ℂ) amplitude := by
  let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
    0 v m probeEnergy broadening disorderStrength hbar pMax radius
  let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
    1 v m probeEnergy broadening disorderStrength hbar pMax radius
  let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
    .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
  have hxy :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_y_zero_eq_neg_x_one
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax
  have htrans : InternalSpace.pauliVectorCoefficient Jy .x =
      -InternalSpace.pauliVectorCoefficient Jx .y := by
    change InternalSpace.pauliVectorCoefficient Jx .y =
      -InternalSpace.pauliVectorCoefficient Jy .x at hxy
    rw [hxy, neg_neg]
  have hsym : GR 0 1 = GR 1 0 := by
    dsimp only [GR, finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix]
    apply congrArg (fun f => (momentumMeasurePrefactor hbar : ℂ) * polarIntegral pMax f)
    funext p
    simp [finiteCutoffContinuumBornDysonRadialGreenEntryKernel]
  refine (finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_antisymmetric_eq
    .psi v m probeEnergy broadening disorderStrength hbar pMax radius).trans ?_
  dsimp only
  rw [finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_neg_radius,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius]
  exact congrArg (fun z : ℂ => z + (starRingEnd ℂ) z)
    ((Matrix.trace_sub _ _).trans
      (InternalSpace.trace_parity_antisymmetric_xz_eq_transverse_minors Jx GR Jy hsym htrans))

/-- Exact SO(2) rotation of the full Gaussian X/Psi trace, expressed in the
canonical radial source-pair tensor. Both current insertions are rotated,
while their common spinor conjugations cancel under the trace. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_polarPoint2D_eq_radial_tensor
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius angle : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let tensor : Matrix (Fin 2) (Fin 2) ℂ :=
      finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        diagram v m probeEnergy broadening disorderStrength hbar pMax radius
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Real.cos angle, -Real.sin angle; Real.sin angle, Real.cos angle]
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) = (R * tensor * Rᵀ) 0 1 := by
  let U := inPlaneSpinRotation angle
  let Ui := inPlaneSpinRotation (-angle)
  let greenR : ℝ → InternalSpace.PauliMatrix := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ
  let greenA : ℝ → InternalSpace.PauliMatrix := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ
  let current : Fin 2 → ℝ → InternalSpace.PauliMatrix := fun source ρ =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      source v m probeEnergy broadening disorderStrength hbar pMax ρ
  let rotated : Fin 2 → ℝ → InternalSpace.PauliMatrix := fun source ρ =>
    if source = 0 then
      (((Real.cos angle : ℝ) : ℂ)) • current 0 ρ -
        (((Real.sin angle : ℝ) : ℂ)) • current 1 ρ
    else
      (((Real.sin angle : ℝ) : ℂ)) • current 0 ρ +
        (((Real.cos angle : ℝ) : ℂ)) • current 1 ρ
  have hR (ρ : ℝ) :
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
          .retarded v m probeEnergy broadening disorderStrength hbar pMax
          (polarPoint2D ρ angle) = U * greenR ρ * Ui :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ angle
  have hA (ρ : ℝ) :
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
          .advanced v m probeEnergy broadening disorderStrength hbar pMax
          (polarPoint2D ρ angle) = U * greenA ρ * Ui :=
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ angle
  have hJ (source : Fin 2) (ρ : ℝ) :
      finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
          source v m probeEnergy broadening disorderStrength hbar pMax
          (polarPoint2D ρ angle) = U * rotated source ρ * Ui := by
    simpa only [U, Ui, rotated, current] using
      (finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_sourceRotation
        source v m probeEnergy broadening disorderStrength hbar pMax ρ angle
        hbroadening hdisorder hpMax)
  have hposition : -(polarPoint2D radius angle) =
      polarPoint2D (-radius) angle := neg_polarPoint2D radius angle
  have hbridge :
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
          diagram v m probeEnergy broadening disorderStrength hbar pMax
          (polarPoint2D radius angle) =
        gaussianCrossedTraceKernel diagram
          (fun ρ => U * greenR ρ * Ui)
          (fun ρ => U * greenA ρ * Ui)
          (fun source ρ => U * rotated source ρ * Ui) radius := by
    cases diagram <;>
      simp only [finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel,
        gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord] <;>
      rw [hposition] <;>
      simp only [hJ, hR, hA]
  calc
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) =
      gaussianCrossedTraceKernel diagram greenR greenA rotated radius := by
        rw [hbridge]
        refine congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1)
          (gaussianCrossedTraceTensor_conjugate diagram greenR greenA rotated radius U Ui ?_)
        simpa only [neg_neg] using inPlaneSpinRotation_mul_inverse (-angle)
    _ = _ := by
      exact congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1)
        (gaussianCrossedTraceKernel_rotated_sources
          diagram greenR greenA current radius (Real.cos angle) (Real.sin angle))

/-- The antisymmetric radial profile is the mean of the Cartesian kernel
on two perpendicular axes and is integrable on every finite radial interval. -/
theorem intervalIntegrable_gaussianCrossed_antisymmetric
    (diagram : GaussianCrossedDiagram) (v m μ η g ℏ P R : ℝ) [NeZero ℏ]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) *
      ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
          diagram v m μ η g ℏ P r 0 1 -
        finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
          diagram v m μ η g ℏ P r 1 0) / 2)) volume 0 R := by
  have hc (θ : ℝ) : Continuous (fun r => finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g ℏ P (polarPoint2D r θ)) :=
    (continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
      diagram v m μ η g ℏ P hη hg hP).comp (continuous_polarPoint2D continuous_id continuous_const)
  apply ((Complex.continuous_ofReal.mul
    (((hc 0).add (hc (Real.pi / 2))).div_const 2)).intervalIntegrable _ _).congr
  intro r _
  dsimp only
  simp [fun θ => finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_polarPoint2D_eq_radial_tensor
    diagram v m μ η g ℏ P r θ hη hg hP, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

/-- At finite cutoffs, SO(2) covariance and the planar rotation average
select the antisymmetric part of the radial trace tensor for both X and Psi. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace_of_regulated
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
        diagram v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
              finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2) := by
  unfold finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro radius _
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
      diagram v m probeEnergy broadening disorderStrength hbar pMax radius
  have hθ : IntervalIntegrable (fun angle =>
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m probeEnergy broadening
        disorderStrength hbar pMax (polarPoint2D radius angle)) volume 0 (2 * Real.pi) :=
    ((continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m probeEnergy
      broadening disorderStrength hbar pMax hbroadening hdisorder hpMax).comp
        (continuous_polarPoint2D continuous_const continuous_id)).intervalIntegrable _ _
  have hrot (angle : ℝ) :=
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_polarPoint2D_eq_radial_tensor
      diagram v m probeEnergy broadening disorderStrength hbar pMax radius angle
      hbroadening hdisorder hpMax
  have _hrot := hθ.congr fun {angle} _ => hrot angle
  dsimp only
  rw [intervalIntegral.integral_const_mul]
  simp_rw [hrot]
  rw [mul_left_comm ((2 * Real.pi : ℝ) : ℂ)]
  congr 1
  have h := integral_rotation_conjugation A 0 1
  simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero, zero_add,
    Matrix.transpose_apply] using h

private theorem intervalIntegral_im_zero {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ r, (f r).im = 0) :
    (∫ r in a..b, f r).im = 0 := by
  have him : (fun r => RCLike.im (f r)) = (fun _ => (0 : ℝ)) := funext h
  have _hi : IntervalIntegrable (fun r => RCLike.im (f r)) volume a b := by
    rw [him]
    exact intervalIntegrable_const
  rw [← RCLike.im_eq_complex_im, ← intervalIntegral.intervalIntegral_im hf, him,
    intervalIntegral.integral_zero]

/-- The finite-radius `Psi` integral remains real because its pointwise trace kernel is real. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_psi_im
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
      .psi v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax).im = 0 := by
  apply intervalIntegral_im_zero (intervalIntegrable_crossed_radius .psi
    v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax)
  intro radius
  apply intervalIntegral_im_zero (intervalIntegrable_crossed_angle .psi
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax)
  intro angle
  simp [Complex.mul_im, finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel, gaussianCrossedTraceKernel]

/-- Crossed real-space trace integral with the two Gaussian disorder correlators attached.

The Born disorder parameter is the scalar two-point correlator amplitude used throughout the
massive-Dirac disorder stack. A crossed `X` or `Psi` diagram contains two such correlator lines, so
this boundary multiplies the regulated trace integral by `disorderStrength²`. Charge/current and
`e² / h` conductivity normalization remain downstream. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) : ℂ :=
  (((disorderStrength ^ 2 : ℝ) : ℂ)) *
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
      diagram v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax

end

end QuantumTheory.Models.MassiveDirac
