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

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

open MeasureTheory
open scoped Interval

/-- Finite-radius integral of the model-specific finite-cutoff finite-`η` Gaussian crossed trace
kernel. This is the regulated real-space integral underlying Ado et al. Eq. (13), before the two
crossed disorder correlators and the physical conductivity normalization are attached. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) : ℂ :=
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
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (measured source : Fin 2) : ℂ :=
  gaussianCrossedTraceKernel diagram
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ)
    (fun axis ρ =>
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        (if axis = 0 then measured else source)
        v m probeEnergy broadening disorderStrength hbar pMax ρ)
    radius

/-- The physically relevant antisymmetric radial source tensor reduces,
without regulator assumptions, to one X trace of a difference or one Psi
trace-difference amplitude plus its Hermitian-conjugate partner. This is the
exact remaining matrix algebra to be evaluated after angular projection. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_antisymmetric_eq
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) :
    let greenR : ℝ → Matrix2 := fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ
    let greenA : ℝ → Matrix2 := fun ρ =>
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ
    let current : Fin 2 → ℝ → Matrix2 := fun source ρ =>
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
  dsimp only
  let greenR : ℝ → Matrix2 := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ
  let greenA : ℝ → Matrix2 := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ
  let current : Fin 2 → ℝ → Matrix2 := fun source ρ =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      source v m probeEnergy broadening disorderStrength hbar pMax ρ
  exact gaussianCrossedTraceKernel_sub_swapped diagram greenR greenA current radius

/-- Using the integrated transverse current relation, the antisymmetric
X radial trace factors into three independent products of Pauli minors.
Unlike the preceding xz-plane formula, the redundant source-y x component
does not appear. This is at finite broadening and momentum cutoff. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_transverse_minors
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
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
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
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
    dsimp only [GR]
    rw [finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_apply_eq_entryKernel_integral,
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_apply_eq_entryKernel_integral]
    apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
    apply intervalIntegral.integral_congr
    intro p _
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
    (v m probeEnergy broadening disorderStrength hbar pMax radius angle : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let tensor := finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
      diagram v m probeEnergy broadening disorderStrength hbar pMax radius
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) =
      (((Real.cos angle : ℝ) : ℂ) ^ 2) * tensor 0 1 -
        (((Real.sin angle : ℝ) : ℂ) ^ 2) * tensor 1 0 +
        (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
          (tensor 0 0 - tensor 1 1) := by
  let U := inPlaneSpinRotation angle
  let Ui := inPlaneSpinRotation (-angle)
  let greenR : ℝ → Matrix2 := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ρ
  let greenA : ℝ → Matrix2 := fun ρ =>
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ρ
  let current : Fin 2 → ℝ → Matrix2 := fun source ρ =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      source v m probeEnergy broadening disorderStrength hbar pMax ρ
  let rotated : Fin 2 → ℝ → Matrix2 := fun source ρ =>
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
        gaussianCrossedTraceKernel, gaussianCrossedTraceWord] <;>
      rw [hposition] <;>
      simp only [hJ, hR, hA]
  calc
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
        diagram v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) =
      gaussianCrossedTraceKernel diagram greenR greenA rotated radius := by
        rw [hbridge]
        apply gaussianCrossedTraceKernel_conjugate
        simpa only [neg_neg] using inPlaneSpinRotation_mul_inverse (-angle)
    _ = _ := by
      have ht (a b : Fin 2) :
          finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
              diagram v m probeEnergy broadening disorderStrength hbar pMax radius a b =
            gaussianCrossedTraceKernel diagram greenR greenA
              (fun axis ρ => if axis = 0 then current a ρ else current b ρ) radius := by
        change gaussianCrossedTraceKernel diagram greenR greenA
          (fun axis ρ => current (if axis = 0 then a else b) ρ) radius = _
        apply congrArg (fun J : Fin 2 → ℝ → Matrix2 =>
          gaussianCrossedTraceKernel diagram greenR greenA J radius)
        funext axis ρ
        split_ifs <;> rfl
      have h01 : (fun (axis : Fin 2) (ρ : ℝ) =>
          if axis = 0 then current 0 ρ else current 1 ρ) = current := by
        funext axis ρ
        fin_cases axis <;> rfl
      rw [gaussianCrossedTraceKernel_rotated_sources
        diagram greenR greenA current radius (Real.cos angle) (Real.sin angle)]
      simp only [ht, ite_self, h01]

/-- If the full angular crossed trace transforms as the `xy` component of
its canonical radial source-pair trace tensor under SO(2), the *complete*
finite-radius real-space integral is the radial integral of the antisymmetric
`xy-yx` sector.

The rotation-covariance hypothesis is explicit: it is not implied by the
radial-axis Fourier identities alone and must be established from
the model's Green/current rotation laws. This theorem performs the angular
projection, not the remaining radial or regulator limits. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ)
    (hrotation : ∀ radius angle : ℝ,
      let tensor := finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
        diagram v m probeEnergy broadening disorderStrength hbar pMax radius
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
          diagram v m probeEnergy broadening disorderStrength hbar pMax
          (polarPoint2D radius angle) =
        (((Real.cos angle : ℝ) : ℂ) ^ 2) * tensor 0 1 -
          (((Real.sin angle : ℝ) : ℂ) ^ 2) * tensor 1 0 +
          (((Real.cos angle : ℝ) : ℂ) * ((Real.sin angle : ℝ) : ℂ)) *
            (tensor 0 0 - tensor 1 1)) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
        diagram v m probeEnergy broadening disorderStrength hbar pMax rMax =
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
  simp_rw [hrotation, intervalIntegral.integral_const_mul]
  rw [mul_left_comm ((2 * Real.pi : ℝ) : ℂ)]
  congr 1
  have h := integral_rotation_conjugation A 0 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h
  have hxy : (∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Real.cos t : ℂ) * A 0 0 - (Real.sin t : ℂ) * A 1 0) * (Real.sin t : ℂ) +
      ((Real.cos t : ℂ) * A 0 1 - (Real.sin t : ℂ) * A 1 1) * (Real.cos t : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * ((A 0 1 - A 1 0) / 2) := by
    simpa [sub_eq_add_neg] using h
  refine Eq.trans ?_ hxy
  apply intervalIntegral.integral_congr
  intro angle _
  dsimp [A]
  ring

/-- The regulated Gaussian X/Psi real-space integral reduces unconditionally to
the antisymmetric radial source-pair tensor once the finite-broadening
integrability assumptions are supplied. This discharges the
model-specific angular-rotation hypothesis using the proved Green/current
SO(2) covariance, without taking any regulator limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace_of_regulated
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
        diagram v m probeEnergy broadening disorderStrength hbar pMax rMax =
      (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
              finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2) := by
  apply finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace
    diagram v m probeEnergy broadening disorderStrength hbar pMax rMax
  intro radius angle
  exact finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel_polarPoint2D_eq_radial_tensor
    diagram v m probeEnergy broadening disorderStrength hbar pMax radius angle
    hbroadening hdisorder hpMax

/-- The finite-radius `Psi` integral remains real because its pointwise trace kernel is real. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_psi_im
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) :
    (finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
      .psi v m probeEnergy broadening disorderStrength hbar pMax rMax).im = 0 := by
  unfold finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
  rw [← Complex.conj_eq_iff_im, ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro radius _
  dsimp only
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro angle _
  dsimp only
  rw [Complex.conj_eq_iff_im]
  simp [Complex.mul_im, finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel]

/-- Crossed real-space trace integral with the two Gaussian disorder correlators attached.

The Born disorder parameter is the scalar two-point correlator amplitude used throughout the
massive-Dirac disorder stack. A crossed `X` or `Psi` diagram contains two such correlator lines, so
this boundary multiplies the regulated trace integral by `disorderStrength²`. Charge/current and
`e² / h` conductivity normalization remain downstream. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) : ℂ :=
  (((disorderStrength ^ 2 : ℝ) : ℂ)) *
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral
      diagram v m probeEnergy broadening disorderStrength hbar pMax rMax

end

end QuantumTheory.Models.MassiveDirac
