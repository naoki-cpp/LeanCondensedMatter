import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Math.Analysis.Calculus.EntrywiseIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Green
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Transport.Analysis.PolarFourier
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility

set_option linter.style.header false

/-!
# Finite-cutoff real-space realization of Gaussian crossed Hall blocks

This module connects the crossed trace boundary to the massive-Dirac finite-cutoff finite-broadening
Born-Dyson data. The real-space Green field is consumed from the disorder-owned Born-Dyson
real-space propagator. The crossed current block applies the shared physical-momentum polar Fourier
transform entrywise to an advanced Green matrix, the diagonal crossed-sector in-plane Pauli vertex,
and a retarded Green matrix, in the order appearing in Ado et al., EPL 111, 37004 (2015), Eq. (14).

For the crossed sector, Eq. (14) uses only the diagonal factor `F = 1 / (1 - A)` of the dressed
current from Eq. (11). Accordingly the current block below resums only the longitudinal current-rung
coordinate and applies that common scalar to the requested Cartesian Pauli direction. The transverse
`F² B` part of the full local retarded-advanced dressed current, and the corresponding higher-order
feedback into the exact two-component fixed point, are deliberately not inserted into `J_r`.
On the positive real-space radial axis the quadratic angular product is represented by the shared
finite Fourier expansion and reduced exactly to the zeroth, first-cosine, and
second-cosine full-angle radial Fourier kernels. The finite momentum cutoff and external broadening
remain explicit; no cutoff removal, zero-broadening limit, weak-disorder reduction, real-space `r`
integration, or crossed conductivity value is claimed here.

The scalar and Pauli-vector coefficients of the radial crossed-current block are
finite-interval integrals of its pointwise Pauli coefficients, with the physical
momentum-measure prefactor.
-/

namespace QuantumTheory.Models.MassiveDirac

open InternalSpace

open AngularHarmonics

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory

/-- Diagonal dressed-current factor used by the Gaussian crossed sector.

This is the finite-`η` diagonal ladder resummation `(1 - A)⁻¹`, where `A` is the longitudinal
source-`x` current-rung coefficient. It is the regularized repository counterpart of the factor `F`
retained in Ado et al. Eq. (14), rather than the complete two-component dressed-current fixed point. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax

private def gaussianCrossedCurrentCoefficientVector
    (source : Fin 2) (factor : ℂ) : Fin 2 → ℂ :=
  fun direction => if direction = source then factor else 0

private theorem gaussianCrossedCurrentCoefficientVector_vertex
    (source : Fin 2) (factor : ℂ) :
    gaussianCrossedCurrentCoefficientVector source factor 0 • InternalSpace.pauliX +
        gaussianCrossedCurrentCoefficientVector source factor 1 • InternalSpace.pauliY =
      factor • inPlanePauli source := by
  fin_cases source <;>
    simp [gaussianCrossedCurrentCoefficientVector, inPlanePauli,
      inPlanePauliAxis, InternalSpace.pauliBasis]

/-- Matrix-valued radial momentum kernel of the Gaussian-crossed current block, with
angular harmonics reduced to the finite-cutoff `K0` / `K1` / `K2` radial kernels. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) : InternalSpace.PauliMatrix :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let coefficients := gaussianCrossedCurrentCoefficientVector source factor
  let advanced := finiteCutoffContinuumBornDysonRadialPauliData
    .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := finiteCutoffContinuumBornDysonRadialPauliData
    .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let harmonics :=
    polarPauliInPlaneHarmonics advanced.1 (advanced.2 .x) (advanced.2 .z) retarded.1 (retarded.2 .x) (retarded.2 .z) coefficients
  (p : ℂ) •
    (polarFourierAngularKernel 0 (p * radius / hbar) • harmonics 0 +
      polarFourierAngularKernel 1 (p * radius / hbar) • harmonics.cosMode 1 +
      polarFourierAngularKernel 2 (p * radius / hbar) • harmonics.cosMode 2)

private theorem continuous_weighted_polarPauliInPlaneHarmonics_entry
    {aL bL dL aR bR dR k0 k1 k2 : ℝ → ℂ}
    (coefficients : Fin 2 → ℂ) (i j : Fin 2)
    (haL : Continuous aL) (hbL : Continuous bL) (hdL : Continuous dL)
    (haR : Continuous aR) (hbR : Continuous bR) (hdR : Continuous dR)
    (hk0 : Continuous k0) (hk1 : Continuous k1) (hk2 : Continuous k2) :
    Continuous fun p : ℝ =>
      let h := polarPauliInPlaneHarmonics (aL p) (bL p) (dL p)
        (aR p) (bR p) (dR p) coefficients
      ((p : ℂ) • (k0 p • h 0 + k1 p • h.cosMode 1 +
        k2 p • h.cosMode 2)) i j := by
  let h (p : ℝ) := polarPauliInPlaneHarmonics (aL p) (bL p) (dL p)
    (aR p) (bR p) (dR p) coefficients
  have hα : Continuous (fun _ : ℝ => coefficients 0) := continuous_const
  have hβ : Continuous (fun _ : ℝ => coefficients 1) := continuous_const
  have hI : Continuous (fun _ : ℝ => Complex.I) := continuous_const
  have hX : Continuous (fun _ : ℝ => InternalSpace.pauliX) := continuous_const
  have hY : Continuous (fun _ : ℝ => InternalSpace.pauliY) := continuous_const
  have hZ : Continuous (fun _ : ℝ => InternalSpace.pauliZ) := continuous_const
  have hId : Continuous (fun _ : ℝ => (1 : InternalSpace.PauliMatrix)) := continuous_const
  have hc0 := (haL.mul haR).sub (hdL.mul hdR)
  have hcxy := hI.mul ((haR.mul hdL).sub (haL.mul hdR))
  have hscalar := (haR.mul hbL).add (haL.mul hbR)
  have hscalarMix := (hbR.mul hdL).sub (hbL.mul hdR)
  have hmass := (hbR.mul hdL).add (hbL.mul hdR)
  have hmassMix := (haL.mul hbR).sub (haR.mul hbL)
  have hbb := hbL.mul hbR
  have h0 : Continuous (fun p => (h p) 0) := by
    simp only [h, polarPauliInPlaneHarmonics, Finsupp.ofQuadratic_zero]
    exact (((hc0.mul hα).sub (hcxy.mul hβ)).smul hX).add
      (((hcxy.mul hα).add (hc0.mul hβ)).smul hY)
  have h1 : Continuous (fun p => (h p).cosMode 1) := by
    simp only [h, polarPauliInPlaneHarmonics, Finsupp.cosMode_ofQuadratic_1, Matrix.cons_val_zero]
    exact (((hscalar.mul hα).sub ((hI.mul hscalarMix).mul hβ)).smul hId).add
      (((hmass.mul hα).sub ((hI.mul hmassMix).mul hβ)).smul hZ)
  have h2 : Continuous (fun p => (h p).cosMode 2) := by
    simp only [h, polarPauliInPlaneHarmonics, Finsupp.cosMode_ofQuadratic_2, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hbb.mul hα).smul hX).sub ((hbb.mul hβ).smul hY)
  have hw : Continuous (fun p : ℝ =>
      (p : ℂ) • (k0 p • (h p) 0 + k1 p • (h p).cosMode 1 +
        k2 p • (h p).cosMode 2)) :=
    Complex.continuous_ofReal.smul (((hk0.smul h0).add (hk1.smul h1)).add (hk2.smul h2))
  have heval : Continuous (fun M : InternalSpace.PauliMatrix => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact heval.comp hw

/-- In the finite-broadening finite-cutoff regime, every Gaussian-crossed radial current
entry kernel is continuous in radial momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (i j : Fin 2) :
    Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
        source v m probeEnergy broadening disorderStrength hbar pMax radius p i j := by
  have ha (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
      side v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hb (axis : InternalSpace.PauliAxis) (side : SpectralSide) :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      axis side v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have harg : Continuous (fun p : ℝ => p * radius / hbar) := by fun_prop
  exact continuous_weighted_polarPauliInPlaneHarmonics_entry
    (gaussianCrossedCurrentCoefficientVector source
      (finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
        v m probeEnergy broadening disorderStrength hbar pMax)) i j
    (ha .advanced) (hb .x .advanced) (hb .z .advanced)
    (ha .retarded) (hb .x .retarded) (hb .z .retarded)
    ((continuous_polarFourierAngularKernel 0).comp harg)
    ((continuous_polarFourierAngularKernel 1).comp harg)
    ((continuous_polarFourierAngularKernel 2).comp harg)

/-- In the finite-broadening finite-cutoff regime, every Gaussian-crossed radial current entry
kernel is interval integrable on the regulated radial momentum interval. -/
theorem intervalIntegrable_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (i j : Fin 2) :
    IntervalIntegrable
      (fun p : ℝ => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
        source v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
      MeasureTheory.volume 0 pMax :=
  (continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
    source v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax i j).intervalIntegrable 0 pMax

/-- Fourier transform of the ordered current sandwich `G_side V G_opposite`. The vertex is
supplied explicitly: use the bare vertex for a cyclic bare bubble, not a ladder fixed point.
The finite polar cutoff, positive Fourier phase and `d²p/(2πℏ)²` measure are unchanged. -/
noncomputable def finiteCutoffContinuumBornDysonFourierVertex
    (side : SpectralSide) (vertex : InternalSpace.PauliMatrix)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (r : Fin 2 → ℝ) : InternalSpace.PauliMatrix :=
  fun i j =>
    finiteCutoffMomentumPolarInverseFourier hbar pMax
      (fun p θ =>
        (finiteCutoffContinuumBornDysonGreenMatrix
            side v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax *
          vertex *
          finiteCutoffContinuumBornDysonGreenMatrix
            side.opposite v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax) i j)
      r

/-- The polar momentum symbol of a two-Green vertex is continuous at finite width. -/
theorem continuous_bornDyson_polar_sandwich
    (s t : SpectralSide) (V : InternalSpace.PauliMatrix) (v m E η W hbar P : ℝ) [NeZero hbar] (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let G := fun u p θ => finiteCutoffContinuumBornDysonGreenMatrix u v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
    Continuous (Function.uncurry fun p θ => (G s p θ * V * G t p θ) i j) := by
  intro G
  have hG (u : SpectralSide) : Continuous (fun q : ℝ × ℝ => G u q.1 q.2) := by
    have hc := continuous_finiteCutoffContinuumBornDysonGreenMatrix u v m E η W hbar P hη hW hP
    simpa only [Function.comp_def, polarPoint2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      G] using hc.comp (continuous_polarPoint2D continuous_fst continuous_snd)
  have hv := ((hG s).mul (continuous_const (y := V))).mul (hG t)
  exact (continuous_apply j).comp ((continuous_apply i).comp hv)

/-- Constant vertex weights factor out before any trace or conjugation, also when the
weight vanishes. In particular, diagonal ladder dressing is not a change of Fourier measure. -/
theorem finiteCutoffContinuumBornDysonFourierVertex_smul
    (side : SpectralSide) (c : ℂ) (V : InternalSpace.PauliMatrix)
    (v m E η W hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ) (r : Fin 2 → ℝ)
    (_hη : η ≠ 0) (_hW : 0 ≤ W) (_hP : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonFourierVertex side (c • V) v m E η W hbar pMax r =
      c • finiteCutoffContinuumBornDysonFourierVertex side V v m E η W hbar pMax r := by
  ext i j
  simp only [finiteCutoffContinuumBornDysonFourierVertex, finiteCutoffMomentumPolarInverseFourier,
    mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ c, polarIntegral_const_mul]
  exact mul_left_comm _ _ _

/-- Even the clean massive Dirac propagator has a finite-regulator orientation defect
before Fourier transformation. At zero momentum the bare y-current difference is purely
x-polarized, with numerator `−4mη` and the two resolvent denominators. This is a statement
about the integrand, not a lower bound on the integrated Hall signal. -/
theorem clean_zeroMomentum_yCurrent_orientation_defect
    (v m E η hbar pMax : ℝ) [NeZero hbar] (hη : η ≠ 0) (hP : 0 ≤ pMax) :
    let G := fun s => finiteCutoffContinuumBornDysonGreenMatrix s v m 0 0 E η 0 hbar pMax
    let D := fun s => finiteCutoffContinuumBornDysonDenominator s v m 0 0 E η 0 hbar pMax
    G .retarded * InternalSpace.pauliY * G .advanced - G .advanced * InternalSpace.pauliY * G .retarded =
      ((D .retarded)⁻¹ * (D .advanced)⁻¹ * (-4 * (m : ℂ) * η)) • InternalSpace.pauliX := by
  let D := fun s => finiteCutoffContinuumBornDysonDenominator s v m 0 0 E η 0 hbar pMax
  have _hd (s : SpectralSide) : D s ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero s v m 0 0 E η 0 hbar pMax hη le_rfl hP
  have _hclean (s : SpectralSide) : pauliGreenDenominator s v m 0 0 E η ≠ 0 :=
    pauliGreenDenominatorOfRegulator_ne_zero v m 0 0 E _ (s.regulator_ne_zero hη)
  let N := fun s => spectralParameter s E η • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ
  have hG (s : SpectralSide) :
      finiteCutoffContinuumBornDysonGreenMatrix s v m 0 0 E η 0 hbar pMax = (D s)⁻¹ • N s := by
    have heq := finiteCutoffContinuumBornDysonDenominator_zero_disorder s v m 0 0 E η hbar pMax
    unfold finiteCutoffContinuumBornDysonDenominator at heq
    rw [finiteCutoffContinuumBornDysonGreenMatrix, massiveDiracGreenMatrix, heq,
      diracGreenReciprocal_of_ne_zero (_hclean s)]
    simp [D, N, finiteCutoffContinuumBornEffectiveEnergy, finiteCutoffContinuumBornEffectiveMass]
  have hN : N .retarded * InternalSpace.pauliY * N .advanced - N .advanced * InternalSpace.pauliY * N .retarded =
      (-4 * (m : ℂ) * η) • InternalSpace.pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, spectralParameterOfRegulator, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq]
  dsimp only
  rw [hG, hG]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (D .advanced)⁻¹ (D .retarded)⁻¹, ← smul_sub, hN, smul_smul]

private theorem fourierVertex_reflectedGreen
    (side : SpectralSide) (v m E η W hbar pMax p θ : ℝ) [NeZero hbar] :
    let G := fun φ : ℝ => finiteCutoffContinuumBornDysonGreenMatrix side v m
      (p * Real.cos φ) (p * Real.sin φ) E η W hbar pMax
    G (2 * Real.pi - θ) = (G θ).transpose := by
  dsimp only
  rw [finiteCutoffContinuumBornDysonGreenMatrix_polar_eq,
    finiteCutoffContinuumBornDysonGreenMatrix_polar_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarPauliMatrix, pauliX, pauliY, pauliZ, Real.sin_two_pi_sub, Real.cos_two_pi_sub]

private theorem polarIntegral_reflect (P : ℝ) (f g : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (he : ∀ p θ : ℝ, g p (2 * Real.pi - θ) = f p θ) :
    (∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..(2 * Real.pi), f p θ) =
      ∫ p in (0 : ℝ)..P, ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ := by
  have _hr := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 (2 * Real.pi)
  have _hl := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 (2 * Real.pi)
  apply intervalIntegral.integral_congr
  intro p _
  have hgc : Continuous (g p) := hg.comp ((continuous_const (y := p)).prodMk continuous_id)
  have _hfr := hgc.comp ((continuous_const (y := 2 * Real.pi)).sub continuous_id)
  have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), g p (2 * Real.pi - θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ := by
    simpa using (intervalIntegral.integral_comp_sub_left (f := g p)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi))
  exact (intervalIntegral.integral_congr (fun θ _ => (he p θ).symm)).trans h

private theorem polarInverseFourier_reflect (hbar P : ℝ) [NeZero hbar] (r : Fin 2 → ℝ)
    (f g : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (he : ∀ p θ : ℝ, g p (2 * Real.pi - θ) = f p θ) :
    finiteCutoffMomentumPolarInverseFourier hbar P f r =
      finiteCutoffMomentumPolarInverseFourier hbar P g ![r 0, -r 1] := by
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hf,
    finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ _ _ hg]
  apply congrArg (((momentumMeasurePrefactor hbar : ℝ) : ℂ) * ·)
  refine polarIntegral_reflect P _ _ (continuous_polarFourierIntegrand hbar r f hf)
    (continuous_polarFourierIntegrand hbar ![r 0, -r 1] g hg) ?_
  intro p θ
  simp [he, dotProduct, Fin.sum_univ_two, polarPoint2D, Real.cos_two_pi_sub, Real.sin_two_pi_sub]

/-- Reversing the two Green legs of a massive-Dirac current requires transposing the vertex
and the result, and reflecting the separation in the x axis. This is a transpose, **not**
an adjoint: the phase stays positive and a complex dressing factor is not conjugated.
There is no regulator limit, on-shell replacement, or discarded transverse harmonic. -/
theorem finiteCutoffContinuumBornDysonFourierVertex_opposite
    (side : SpectralSide) (V : InternalSpace.PauliMatrix) (v m E η W hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax : ℝ) (r : Fin 2 → ℝ) (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonFourierVertex side.opposite V v m E η W hbar pMax r =
      (finiteCutoffContinuumBornDysonFourierVertex side V.transpose v m E η W hbar pMax
        ![r 0, -r 1]).transpose := by
  let G (s : SpectralSide) (p θ : ℝ) := finiteCutoffContinuumBornDysonGreenMatrix s v m
    (p * Real.cos θ) (p * Real.sin θ) E η W hbar pMax
  have hG (s : SpectralSide) (p θ : ℝ) :
      G s p (2 * Real.pi - θ) = (G s p θ).transpose :=
    fourierVertex_reflectedGreen s v m E η W hbar pMax p θ
  ext i j
  change finiteCutoffMomentumPolarInverseFourier hbar pMax
    (fun p θ => (G side.opposite p θ * V * G side.opposite.opposite p θ) i j) r =
    finiteCutoffMomentumPolarInverseFourier hbar pMax
      (fun p θ => (G side p θ * V.transpose * G side.opposite p θ) j i) ![r 0, -r 1]
  apply polarInverseFourier_reflect
  · exact continuous_bornDyson_polar_sandwich side.opposite side.opposite.opposite V v m E η W hbar pMax i j hη hW hP
  · exact continuous_bornDyson_polar_sandwich side side.opposite V.transpose v m E η W hbar pMax j i hη hW hP
  intro p θ
  rw [hG, hG, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  simp [Matrix.mul_assoc]

/-- Source-indexed finite-cutoff finite-`η` Gaussian-crossed real-space current block.

This is the regularized massive-Dirac realization of the `J_r` object entering the crossed trace
kernel. Its Fourier integrand is `Gᴬ (F σ_source) Gᴿ`, with `F` supplied by the diagonal ladder
resummation above. The transverse component of the full local dressed vertex is intentionally absent,
matching the leading crossed-sector reduction used in Ado et al. Eq. (14). -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (r : Fin 2 → ℝ) : InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornDysonFourierVertex .advanced
    (finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax • inPlanePauli source)
    v m probeEnergy broadening disorderStrength hbar pMax r

/-- Restriction of the Gaussian crossed current block to the radial axis.
Its entrywise kernel representation retains exactly the first three cosine channels. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
    source v m probeEnergy broadening disorderStrength hbar pMax (polarPoint2D radius 0)

/-- Scalar Pauli coefficient of a positive-radius Gaussian-crossed current block. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  InternalSpace.pauliScalarCoefficient
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      source v m probeEnergy broadening disorderStrength hbar pMax radius)

/-- Axis-indexed Pauli coefficient of a positive-radius Gaussian-crossed current block. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
    (axis : InternalSpace.PauliAxis) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) : ℂ :=
  InternalSpace.pauliVectorCoefficient
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      source v m probeEnergy broadening disorderStrength hbar pMax radius) axis

/-- Pointwise scalar Pauli kernel of the positive-axis Gaussian-crossed radial current integrand.
The source-x channel carries the first-cosine scalar harmonic, while source-y carries its mixed
partner. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) : ℂ :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let advanced := finiteCutoffContinuumBornDysonRadialPauliData
    .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := finiteCutoffContinuumBornDysonRadialPauliData
    .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let scalar := retarded.1 * (advanced.2 .x) + advanced.1 * (retarded.2 .x)
  let scalarMix := (retarded.2 .x) * (advanced.2 .z) - (advanced.2 .x) * (retarded.2 .z)
  let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
  if source = 0 then
    (p : ℂ) * (k1 * (scalar * factor))
  else
    (p : ℂ) * (k1 * (-Complex.I * scalarMix * factor))

/-- Pointwise Pauli-vector kernel of the positive-axis Gaussian-crossed radial current integrand.
The two source directions expose the explicit zeroth/first/second angular Fourier channels needed
by the crossed trace. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
    (axis : InternalSpace.PauliAxis) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) : ℂ :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let advanced := finiteCutoffContinuumBornDysonRadialPauliData
    .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := finiteCutoffContinuumBornDysonRadialPauliData
    .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let c0 := advanced.1 * retarded.1 - (advanced.2 .z) * (retarded.2 .z)
  let cxy := Complex.I * (retarded.1 * (advanced.2 .z) - advanced.1 * (retarded.2 .z))
  let mass := (retarded.2 .x) * (advanced.2 .z) + (advanced.2 .x) * (retarded.2 .z)
  let massMix := advanced.1 * (retarded.2 .x) - retarded.1 * (advanced.2 .x)
  let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
  let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
  let k2 := polarFourierAngularKernel 2 (p * radius / hbar)
  match axis with
  | .x =>
      if source = 0 then
        (p : ℂ) * (k0 * (c0 * factor) + k2 * ((advanced.2 .x) * (retarded.2 .x) * factor))
      else
        (p : ℂ) * (k0 * (-cxy * factor))
  | .y =>
      if source = 0 then
        (p : ℂ) * (k0 * (cxy * factor))
      else
        (p : ℂ) * (k0 * (c0 * factor) - k2 * ((advanced.2 .x) * (retarded.2 .x) * factor))
  | .z =>
      if source = 0 then
        (p : ℂ) * (k1 * (mass * factor))
      else
        (p : ℂ) * (k1 * (-Complex.I * massMix * factor))

/-- The crossed current's transverse Pauli coefficients are antisymmetric under exchanging
the spatial source and Pauli directions, already at the finite-cutoff pointwise Fourier-kernel
level. Both sides are the same zeroth-harmonic mixed channel with opposite signs. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_y_zero_eq_neg_x_one
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .y 0 v m probeEnergy broadening disorderStrength hbar pMax radius p =
      -finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel]

/-- The diagonal in-plane crossed-current Pauli kernels separate into a rotationally
isotropic zeroth harmonic and a traceless second harmonic. Their sum removes `K2` and
their difference removes `K0`, before taking any momentum or real-space integral.

This is a finite-cutoff pointwise identity; it neither assumes nor proves convergence of
a regulator limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel_diagonal_harmonics
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) :
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let advanced := finiteCutoffContinuumBornDysonRadialPauliData
      .advanced v m p probeEnergy broadening disorderStrength hbar pMax
    let retarded := finiteCutoffContinuumBornDysonRadialPauliData
      .retarded v m p probeEnergy broadening disorderStrength hbar pMax
    let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
    let k2 := polarFourierAngularKernel 2 (p * radius / hbar)
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius p
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius p
    (jxx + jyy =
      2 * (p : ℂ) * (k0 * ((advanced.1 * retarded.1 - (advanced.2 .z) * (retarded.2 .z)) * factor))) ∧
    (jxx - jyy =
      2 * (p : ℂ) * (k2 * ((advanced.2 .x) * (retarded.2 .x) * factor))) := by
  dsimp only
  constructor <;>
    simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel,
      finiteCutoffContinuumBornDysonRadialPauliData] <;> ring

/-- The pointwise Gaussian-crossed radial current entry kernel has the explicit scalar
first-cosine Pauli coefficient selected by the source direction. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliScalarCoefficient
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) :
    InternalSpace.pauliScalarCoefficient
        (fun i j =>
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
            source v m probeEnergy broadening disorderStrength hbar pMax radius p i j) =
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
        source v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  refine (InternalSpace.pauliScalarCoefficient_eq_entries
    (fun i j => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p i j)).trans ?_
  fin_cases source <;>
    simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel,
      gaussianCrossedCurrentCoefficientVector, polarPauliInPlaneHarmonics,
      InternalSpace.pauliX, InternalSpace.pauliY,
      InternalSpace.pauliZ, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  all_goals ring

/-- The pointwise Gaussian-crossed radial current entry kernel has the explicit source-indexed
Pauli-vector coefficients in the zeroth, first-cosine, and second-cosine Fourier channels. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliVectorCoefficient
    (axis : InternalSpace.PauliAxis) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius p : ℝ) :
    InternalSpace.pauliVectorCoefficient
        (fun i j =>
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
            source v m probeEnergy broadening disorderStrength hbar pMax radius p i j) axis =
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        axis source v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  change InternalSpace.pauliVectorCoefficient
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p) axis = _
  have hx : pauliX = InternalSpace.pauliBasis .x := rfl
  have hy : pauliY = InternalSpace.pauliBasis .y := rfl
  have hz : pauliZ = InternalSpace.pauliBasis .z := rfl
  simp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel,
    polarPauliInPlaneHarmonics, Finsupp.ofQuadratic_zero, Finsupp.cosMode_ofQuadratic_1,
    Finsupp.cosMode_ofQuadratic_2, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, hy, hz,
    InternalSpace.pauliVectorCoefficient_one, InternalSpace.pauliVectorCoefficient_pauliBasis]
  fin_cases source <;> cases axis <;>
    simp [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel,
      gaussianCrossedCurrentCoefficientVector, pauliSandwichInPlaneCoefficients]
  ring_nf
  simp

private theorem continuous_radialCurrentEntryMatrix
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : ℝ => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p) :=
  continuous_matrix fun i j =>
    continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax i j

/-- The scalar projection of the regulated radial current kernel is continuous in momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : ℝ => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p) := by
  let L := InternalSpace.pauliScalarCoefficient
  have hentry := continuous_radialCurrentEntryMatrix
    source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  exact (L.continuous_of_finiteDimensional.comp hentry).congr fun q =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliScalarCoefficient
      source v m probeEnergy broadening disorderStrength hbar pMax radius q

/-- The pauli projection of the regulated radial current kernel is continuous in momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
    (axis : InternalSpace.PauliAxis) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : ℝ => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      axis source v m probeEnergy broadening disorderStrength hbar pMax radius p) := by
  let L := (LinearMap.proj axis).comp InternalSpace.pauliVectorCoefficient
  have hentry := continuous_radialCurrentEntryMatrix
    source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  exact (L.continuous_of_finiteDimensional.comp hentry).congr fun q =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliVectorCoefficient
      axis source v m probeEnergy broadening disorderStrength hbar pMax radius q

/-- Physical momentum-space radial kernel of the Gaussian-crossed current block at
an arbitrary polar real-space angle. In addition to K0 and K1 it contains the
second angular Fourier kernel K2; the cosine and sine weights are retained
before radial-axis specialization. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius angle p : ℝ)
    (i j : Fin 2) : ℂ :=
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let coefficients := gaussianCrossedCurrentCoefficientVector source factor
  let advanced := finiteCutoffContinuumBornDysonRadialPauliData
    .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := finiteCutoffContinuumBornDysonRadialPauliData
    .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let harmonics := polarPauliInPlaneHarmonics
    advanced.1 (advanced.2 .x) (advanced.2 .z)
    retarded.1 (retarded.2 .x) (retarded.2 .z) coefficients
  (p : ℂ) * polarFourierSum AngularHarmonics.quadraticModes
    (harmonics.mapRange (Matrix.entryLinearMap ℂ ℂ i j) (map_zero (Matrix.entryLinearMap ℂ ℂ i j))) (p * radius / hbar) angle

/-- The full-angle `K0/K1/K2` crossed-current Fourier integrand is
the spinor conjugate of the corresponding rotated Cartesian source at
the radial axis. This exact identity is pointwise in radial momentum,
before the remaining finite-cutoff radial integration. -/
private theorem gaussianCrossedAngularCurrentEntryKernel_sourceRotation
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius angle p : ℝ) :
    (fun i j : Fin 2 =>
      finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel
        source v m probeEnergy broadening disorderStrength hbar pMax
        radius angle p i j) =
      inPlaneSpinRotation angle *
        (if source = 0 then
          (((Real.cos angle : ℝ) : ℂ)) •
            (fun i j : Fin 2 =>
              finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
                0 v m probeEnergy broadening disorderStrength hbar pMax radius p i j) -
          (((Real.sin angle : ℝ) : ℂ)) •
            (fun i j : Fin 2 =>
              finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
                1 v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
        else
          (((Real.sin angle : ℝ) : ℂ)) •
            (fun i j : Fin 2 =>
              finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
                0 v m probeEnergy broadening disorderStrength hbar pMax radius p i j) +
          (((Real.cos angle : ℝ) : ℂ)) •
            (fun i j : Fin 2 =>
              finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
                1 v m probeEnergy broadening disorderStrength hbar pMax radius p i j) : InternalSpace.PauliMatrix) *
        inPlaneSpinRotation (-angle) := by
  have hcosSq :
      (((Real.cos angle : ℝ) : ℂ) ^ 2) =
        1 - (((Real.sin angle : ℝ) : ℂ) ^ 2) := by
    exact_mod_cast Real.cos_sq' angle
  simp only [finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel,
    polarFourierSum_quadratic, Finsupp.cosMode_mapRange, Finsupp.sinMode_mapRange,
    Finsupp.mapRange_apply, Matrix.entryLinearMap_apply]
  generalize finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax = factor
  generalize finiteCutoffContinuumBornDysonRadialPauliData
    .advanced v m p probeEnergy broadening disorderStrength hbar pMax = advanced
  generalize finiteCutoffContinuumBornDysonRadialPauliData
    .retarded v m p probeEnergy broadening disorderStrength hbar pMax = retarded
  let H (s : Fin 2) := polarPauliInPlaneHarmonics advanced.1 (advanced.2 .x) (advanced.2 .z)
    retarded.1 (retarded.2 .x) (retarded.2 .z) (gaussianCrossedCurrentCoefficientVector s factor)
  let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
  let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
  let k2 := polarFourierAngularKernel 2 (p * radius / hbar)
  let c : ℂ := Real.cos angle
  let s : ℂ := Real.sin angle
  let radial (a : Fin 2) : InternalSpace.PauliMatrix :=
    (p : ℂ) • (k0 • (H a) 0 + k1 • (H a).cosMode 1 + k2 • (H a).cosMode 2)
  change (p : ℂ) •
      (k0 • (H source) 0 + k1 • (c • (H source).cosMode 1 + s • (H source).sinMode 1) +
        k2 • ((c ^ 2 - s ^ 2) • (H source).cosMode 2 + (c * s) • ((2 : ℂ) • (H source).sinMode 2))) =
    inPlaneSpinRotation angle *
      (if source = 0 then c • radial 0 - s • radial 1 else s • radial 0 + c • radial 1) *
      inPlaneSpinRotation (-angle)
  have hx : inPlaneSpinRotation angle * InternalSpace.pauliX * inPlaneSpinRotation (-angle) =
      c • InternalSpace.pauliX + s • InternalSpace.pauliY :=
    inPlaneSpinRotation_pauliBasis .x angle
  have hy : inPlaneSpinRotation angle * InternalSpace.pauliY * inPlaneSpinRotation (-angle) =
      (-s) • InternalSpace.pauliX + c • InternalSpace.pauliY :=
    inPlaneSpinRotation_pauliBasis .y angle
  have hz : inPlaneSpinRotation angle * InternalSpace.pauliZ * inPlaneSpinRotation (-angle) = InternalSpace.pauliZ :=
    inPlaneSpinRotation_pauliBasis .z angle
  fin_cases source <;>
    simp only [radial, H, Finsupp.ofQuadratic_zero, Finsupp.cosMode_ofQuadratic_1,
      Finsupp.cosMode_ofQuadratic_2, Finsupp.sinMode_ofQuadratic_1, Finsupp.sinMode_ofQuadratic_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, gaussianCrossedCurrentCoefficientVector, polarPauliInPlaneHarmonics,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, hx, hy, hz, inPlaneSpinRotation_mul_inverse]
  all_goals match_scalars
  all_goals ring_nf
  all_goals
    rw [show c ^ 2 = 1 - s ^ 2 from hcosSq]
    ring

/-- Arbitrary-angle polar Fourier representation of the model's crossed-current
matrix. The underlying advanced-current-retarded Pauli sandwich is the same
as in the radial-axis theorem, but both first harmonics and both second
harmonics must be retained at nonzero polar angle. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_eq_angularKernel_integral
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius angle : ℝ)
    (i j : Fin 2) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) i j =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        polarIntegral pMax fun p =>
          finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel
            source v m probeEnergy broadening disorderStrength hbar pMax
            radius angle p i j := by
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let coefficients := gaussianCrossedCurrentCoefficientVector source factor
  let advanced := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRadialPauliData
      .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded := fun p : ℝ =>
    finiteCutoffContinuumBornDysonRadialPauliData
      .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  let harmonics : ℝ → (ℤ →₀ InternalSpace.PauliMatrix) := fun p =>
    polarPauliInPlaneHarmonics
      (advanced p).1 ((advanced p).2 .x) ((advanced p).2 .z)
      (retarded p).1 ((retarded p).2 .x) ((retarded p).2 .z) coefficients
  let entryHarmonics (i j : Fin 2) (p : ℝ) :=
    (harmonics p).mapRange (Matrix.entryLinearMap ℂ ℂ i j) (map_zero (Matrix.entryLinearMap ℂ ℂ i j))
  have hvertex :
      coefficients 0 • InternalSpace.pauliX + coefficients 1 • InternalSpace.pauliY =
        factor • inPlanePauli source := by
    simpa [coefficients] using
      (gaussianCrossedCurrentCoefficientVector_vertex source factor)
  change
    finiteCutoffMomentumPolarInverseFourier hbar pMax
      (fun p θ =>
        (finiteCutoffContinuumBornDysonGreenMatrix
            .advanced v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax *
          (factor • inPlanePauli source) *
          finiteCutoffContinuumBornDysonGreenMatrix
            .retarded v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax) i j)
      (polarPoint2D radius angle) = _
  have hfield :
      (fun p θ =>
        (finiteCutoffContinuumBornDysonGreenMatrix
            .advanced v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax *
          (factor • inPlanePauli source) *
          finiteCutoffContinuumBornDysonGreenMatrix
            .retarded v m (p * Real.cos θ) (p * Real.sin θ)
            probeEnergy broadening disorderStrength hbar pMax) i j) =
        fun p θ => (entryHarmonics i j p).fourierSum AngularHarmonics.quadraticModes θ := by
    funext p θ
    rw [finiteCutoffContinuumBornDysonGreenMatrix_polar_eq,
      finiteCutoffContinuumBornDysonGreenMatrix_polar_eq,
      ← hvertex, polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    simp [entryHarmonics, harmonics, advanced, retarded,
      finiteCutoffContinuumBornDysonRadialPauliData,
      Finsupp.fourierSum_mapRange, Matrix.entryLinearMap_apply]
  rw [hfield]
  simpa [finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    factor, coefficients, harmonics, entryHarmonics, Finsupp.cosMode_mapRange, Finsupp.sinMode_mapRange, Finsupp.mapRange_apply,
    advanced, retarded] using
    (finiteCutoffMomentumPolarInverseFourier_polarPoint2D_harmonics_extended AngularHarmonics.quadraticModes
      hbar pMax radius angle (entryHarmonics i j))


/-- The two-dimensional Fourier definition of the Gaussian crossed current block reduces
to the one-dimensional radial kernel by specializing the full-angle representation to angle zero. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius 0) =
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax radius := by
  rfl

/-- The radial-axis restriction integrates the scalar radial kernel entrywise,
with the same zero extension as the full angular formula. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_apply_eq_entryKernel_integral
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (i j : Fin 2) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax radius i j =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        polarIntegral pMax fun p =>
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
            source v m probeEnergy broadening disorderStrength hbar pMax radius p i j := by
  rw [← finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq,
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_eq_angularKernel_integral]
  apply congrArg (fun f => (momentumMeasurePrefactor hbar : ℂ) * polarIntegral pMax f)
  funext p
  simp [finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel,
    polarFourierSum_quadratic, Finsupp.cosMode_mapRange, Finsupp.sinMode_mapRange,
    Finsupp.mapRange_apply, Matrix.entryLinearMap_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]

/-- In the regulated domain each entry is the integral of its radial harmonic kernel. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_eq_integral
    (source : Fin 2) (v m E η W ℏ : ℝ) [NeZero ℏ] (P r : ℝ)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m E η W ℏ P r =
      fun i j => (momentumMeasurePrefactor ℏ : ℂ) *
        ∫ p in (0 : ℝ)..P,
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
            source v m E η W ℏ P r p i j := by
  ext i j
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_apply_eq_entryKernel_integral,
    polarIntegral_eq_integral
      (intervalIntegrable_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
        source v m E η W ℏ P r hη hW hP i j)]

/-- The exact finite-cutoff Gaussian-crossed real-space current is covariant
under SO(2), including the oriented rotation of its Cartesian source index.
Finite broadening and nonnegative disorder/cutoff ensure both radial source
kernels are interval integrable; no regulator limit is involved. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_sourceRotation
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius angle : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax
        (polarPoint2D radius angle) =
      inPlaneSpinRotation angle *
        (if source = 0 then
          (((Real.cos angle : ℝ) : ℂ)) •
            finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
              0 v m probeEnergy broadening disorderStrength hbar pMax radius -
          (((Real.sin angle : ℝ) : ℂ)) •
            finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
              1 v m probeEnergy broadening disorderStrength hbar pMax radius
        else
          (((Real.sin angle : ℝ) : ℂ)) •
            finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
              0 v m probeEnergy broadening disorderStrength hbar pMax radius +
          (((Real.cos angle : ℝ) : ℂ)) •
            finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
              1 v m probeEnergy broadening disorderStrength hbar pMax radius) *
        inPlaneSpinRotation (-angle) := by
  let radial : Fin 2 → ℝ → InternalSpace.PauliMatrix := fun src p i j =>
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      src v m probeEnergy broadening disorderStrength hbar pMax radius p i j
  let angular : ℝ → InternalSpace.PauliMatrix := fun p i j =>
    finiteCutoffContinuumBornDysonGaussianCrossedAngularCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius angle p i j
  let prefactor : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  let c : ℂ := ((Real.cos angle : ℝ) : ℂ)
  let s : ℂ := ((Real.sin angle : ℝ) : ℂ)
  have hradialInt (src : Fin 2) (i j : Fin 2) :
      IntervalIntegrable (fun p : ℝ => radial src p i j)
        MeasureTheory.volume 0 pMax :=
    intervalIntegrable_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      src v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax i j
  have hpoint (p : ℝ) :
      angular p =
        inPlaneSpinRotation angle *
          (if source = 0 then c • radial 0 p - s • radial 1 p
          else s • radial 0 p + c • radial 1 p) *
          inPlaneSpinRotation (-angle) := by
    exact gaussianCrossedAngularCurrentEntryKernel_sourceRotation
      source v m probeEnergy broadening disorderStrength hbar pMax radius angle p
  ext i j
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_polarPoint2D_eq_angularKernel_integral,
    inPlaneSpinRotation_conjugate_apply]
  change prefactor * polarIntegral pMax (fun p => angular p i j) = _
  have hradial (src : Fin 2) :
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
          src v m probeEnergy broadening disorderStrength hbar pMax radius i j =
        prefactor * ∫ p in (0 : ℝ)..pMax, radial src p i j := by
    rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_eq_integral
      _ _ _ _ _ _ _ _ _ hbroadening hdisorder hpMax]
  have hentry (p : ℝ) :
      angular p i j = inPlaneSpinRotation angle i i *
        (if source = 0 then c * radial 0 p i j - s * radial 1 p i j
          else s * radial 0 p i j + c * radial 1 p i j) *
        inPlaneSpinRotation (-angle) j j := by
    have h := congrArg (fun A : InternalSpace.PauliMatrix => A i j) (hpoint p)
    rw [inPlaneSpinRotation_conjugate_apply] at h
    split_ifs at h ⊢ <;> exact h
  simp_rw [hentry]
  rw [polarIntegral_mul_const, polarIntegral_const_mul]
  split_ifs
  · rw [polarIntegral_eq_integral (((hradialInt 0 i j).const_mul c).sub
      ((hradialInt 1 i j).const_mul s)), intervalIntegral.integral_sub ((hradialInt 0 i j).const_mul c)
      ((hradialInt 1 i j).const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hradial]
    ring
  · rw [polarIntegral_eq_integral (((hradialInt 0 i j).const_mul s).add
      ((hradialInt 1 i j).const_mul c)), intervalIntegral.integral_add ((hradialInt 0 i j).const_mul s)
      ((hradialInt 1 i j).const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hradial]
    ring


/-- Reversing the radial coordinate changes the crossed current block by `σ_z`
conjugation together with the sign of the in-plane current insertion. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax (-radius) =
      -(InternalSpace.pauliZ *
          finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            source v m probeEnergy broadening disorderStrength hbar pMax radius *
          InternalSpace.pauliZ) := by
  let kernel (r p : ℝ) :=
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax r p
  have harg (p : ℝ) : p * (-radius) / hbar = -(p * radius / hbar) := by ring
  have hkernel (p : ℝ) : kernel (-radius) p = -(InternalSpace.pauliZ * kernel radius p * InternalSpace.pauliZ) := by
    simp only [kernel, finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel,
      harg, polarFourierAngularKernel_neg, pow_zero, pow_one,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, neg_one_mul]
    generalize finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax = factor
    generalize finiteCutoffContinuumBornDysonRadialPauliData
      .advanced v m p probeEnergy broadening disorderStrength hbar pMax = advanced
    generalize finiteCutoffContinuumBornDysonRadialPauliData
      .retarded v m p probeEnergy broadening disorderStrength hbar pMax = retarded
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [InternalSpace.pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
      simp [polarPauliInPlaneHarmonics, InternalSpace.pauliX,
        InternalSpace.pauliY, InternalSpace.pauliZ]
  ext i j
  simp only [Matrix.neg_apply, InternalSpace.pauliZ, Matrix.mul_apply,
    Fin.sum_univ_two,
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_apply_eq_entryKernel_integral]
  change (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    polarIntegral pMax (fun p => kernel (-radius) p i j) = _
  simp_rw [hkernel]
  fin_cases i <;> fin_cases j <;>
    simp only [InternalSpace.pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.neg_apply] <;>
    simp [kernel]


/-- Massive-Dirac finite-cutoff finite-`η` realization of the pointwise Gaussian crossed trace
kernel. The remaining real-space integral and conductivity normalization stay downstream. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    (diagram : GaussianCrossedDiagram)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (r : Fin 2 → ℝ) : ℂ :=
  gaussianCrossedTraceKernel diagram
    (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
      .retarded v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
      .advanced v m probeEnergy broadening disorderStrength hbar pMax)
    (fun source =>
      finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
        source v m probeEnergy broadening disorderStrength hbar pMax)
    r


private theorem crossedTrace_right_defect {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A : R → InternalSpace.PauliMatrix) (J : Fin 2 → R → InternalSpace.PauliMatrix) (Y Z : R → InternalSpace.PauliMatrix) (r : R)
    (hY : ∀ ρ, Y ρ = Z ρ) :
    gaussianCrossedTraceKernel d G A (fun s ρ => if s = 0 then J 0 ρ else Y ρ) r =
      gaussianCrossedTraceKernel d G A J r +
        gaussianCrossedTraceKernel d G A
          (fun s ρ => if s = 0 then J 0 ρ else Z ρ - J 1 ρ) r := by
  cases d <;> simp [gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord, hY, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  abel

/-- Exact finite-cutoff comparison of the mixed ordered bubble with the published X/Ψ
kernel. Both vertices here are scaled by the *same diagonal factor* to isolate orientation
from dressing: `FourierVertex_smul` recovers the corresponding factors on bare blocks.
Only the second leg changes. Its defect is a **signed reflected transpose minus the
original current**, inside the trace and, for Ψ, also inside its conjugate. Ado et al.,
[Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4), use the same AR current and
justify diagonal dressing at leading weak disorder. This is not an equality of the bare
quartic coefficient and a resummed weak-disorder conductivity. -/
theorem gaussianCrossed_mixedOrientation_eq_ado_add_defect
    (diagram : GaussianCrossedDiagram) (v m E η W hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax : ℝ) (r : Fin 2 → ℝ) (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ pMax) :
    let G := fun s => finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W hbar pMax
    let F := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W hbar pMax
    let J := fun s => finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
      s v m E η W hbar pMax
    gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced)
        (fun s ρ => if s = 0 then J 0 ρ else
          finiteCutoffContinuumBornDysonFourierVertex .retarded (F • inPlanePauli 1)
            v m E η W hbar pMax ρ) r =
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m E η W hbar pMax r +
        gaussianCrossedTraceKernel diagram (G .retarded) (G .advanced)
          (fun s ρ => if s = 0 then J 0 ρ else -(J 1 ![ρ 0, -ρ 1]).transpose - J 1 ρ) r := by
  dsimp only
  let F := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W hbar pMax
  let J := fun s => finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
    s v m E η W hbar pMax
  have hσ : (inPlanePauli 1).transpose = -inPlanePauli 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inPlanePauli, inPlanePauliAxis, pauliBasis, pauliY]
  have hV : (F • inPlanePauli 1).transpose = (-1 : ℂ) • (F • inPlanePauli 1) := by
    simp [Matrix.transpose_smul, hσ]
  have hY (ρ : Fin 2 → ℝ) :
      finiteCutoffContinuumBornDysonFourierVertex .retarded (F • inPlanePauli 1)
        v m E η W hbar pMax ρ = -(J 1 ![ρ 0, -ρ 1]).transpose := by
    rw [show SpectralSide.retarded = SpectralSide.advanced.opposite by rfl,
      finiteCutoffContinuumBornDysonFourierVertex_opposite _ _ _ _ _ _ _ _ _ _ hη hW hP, hV,
      finiteCutoffContinuumBornDysonFourierVertex_smul _ _ _ _ _ _ _ _ _ _ _ hη hW hP]
    simp [J, finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock, F]
  exact crossedTrace_right_defect diagram _ _ J _ _ r hY

/-- In the finite-broadening finite-cutoff regime, the radial Gaussian-crossed current scalar
coefficient is the momentum-measure prefactor times the integral of its explicit pointwise
Pauli scalar kernel. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient_eq_radialKernel_integral
    (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
        source v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
            source v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  have _hc := continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarKernel
    source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  unfold finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentScalarCoefficient
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_eq_integral
    _ _ _ _ _ _ _ _ _ hbroadening hdisorder hpMax]
  exact LinearMap.prefactor_entrywise_intervalIntegral
    (L := InternalSpace.pauliScalarCoefficient)
    (prefactor := (((momentumMeasurePrefactor hbar : ℝ) : ℂ)))
    (kernel := fun p i j => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
    (hkernel := intervalIntegrable_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax)
    (hpoint := fun p => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliScalarCoefficient
      source v m probeEnergy broadening disorderStrength hbar pMax radius p)

/-- In the finite-broadening finite-cutoff regime, every radial Gaussian-crossed current Pauli component
is the momentum-measure prefactor times the integral of its explicit pointwise Pauli-vector
kernel. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    (axis : InternalSpace.PauliAxis) (source : Fin 2)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        axis source v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
            axis source v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  have _hc := continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
    axis source v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  unfold finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_eq_integral
    _ _ _ _ _ _ _ _ _ hbroadening hdisorder hpMax]
  exact LinearMap.prefactor_entrywise_intervalIntegral
    (L := (LinearMap.proj axis).comp InternalSpace.pauliVectorCoefficient)
    (prefactor := (((momentumMeasurePrefactor hbar : ℝ) : ℂ)))
    (kernel := fun p i j => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
    (hkernel := intervalIntegrable_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel
      source v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax)
    (hpoint := fun p => finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentEntryKernel_pauliVectorCoefficient
      axis source v m probeEnergy broadening disorderStrength hbar pMax radius p)

end

end QuantumTheory.Models.MassiveDirac
