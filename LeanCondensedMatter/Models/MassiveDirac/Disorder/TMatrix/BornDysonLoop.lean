import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Green

set_option linter.style.header false

/-!
# Finite-cutoff Born-Dyson loop for scalar-impurity T-matrices

The concrete loop evaluates the Born-Dyson real-space Green matrix at the spatial origin.
Its regulator, finite cutoff, and physical momentum measure belong to this realization.
The zero-disorder identity relates the loop to the clean radial Green integral; under
W = n_imp v_imp², its quadratic self-energy coefficient is the continuum Born self-energy.
The linear mean-potential term remains separate. The loop and its Born coefficient identities do not assert a self-consistent T-matrix
or an exact disorder average.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- Finite-cutoff Born-Dyson zero-field loop at the spatial origin. Each real-space Green block
already contains the physical momentum measure, so downstream T-matrix data must not attach it
again. -/
noncomputable def finiteCutoffContinuumBornDysonGreenLoopMatrix
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
    side v m probeEnergy broadening disorderStrength hbar pMax (polarPoint2D 0 0)

/-- The Born-Dyson loop is exactly the existing radial physical-momentum integral at radius zero.
This theorem exposes the cutoff and the single momentum-measure prefactor directly in the T-matrix
API. -/
theorem finiteCutoffContinuumBornDysonGreenLoopMatrix_apply_eq_radial_integral
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (i j : Fin 2)
    (_hi : IntervalIntegrable
      (fun p : ℝ => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
        side v m probeEnergy broadening disorderStrength hbar pMax 0 p i j)
      MeasureTheory.volume 0 pMax) :
    finiteCutoffContinuumBornDysonGreenLoopMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax i j =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRadialGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax 0 p i j := by
  rw [finiteCutoffContinuumBornDysonGreenLoopMatrix,
    finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_radialAxis_eq]
  exact
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_apply_eq_entryKernel_integral
      side v m probeEnergy broadening disorderStrength hbar pMax 0 i j _hi

private theorem finiteCutoffContinuumBornDysonRadialGreenEntryKernel_zero_disorder_zero_radius
    (side : SpectralSide)
    (v m probeEnergy broadening hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax p : ℝ) (i j : Fin 2)
    (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornDysonRadialGreenEntryKernel
        side v m probeEnergy broadening 0 hbar pMax 0 p i j =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((continuumBornRadialIntegrandOfRegulator
              .scalar v m probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening) p • (1 : InternalSpace.PauliMatrix) +
            continuumBornRadialIntegrandOfRegulator
              .z v m probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening) p • InternalSpace.pauliZ) i j) := by
  have _hclean : pauliGreenDenominatorOfRegulator v m p 0 probeEnergy (side.regulator broadening) ≠ 0 :=
    pauliGreenDenominatorOfRegulator_ne_zero v m p 0 probeEnergy _ (side.regulator_ne_zero hbroadening)
  have _hd : finiteCutoffContinuumBornDysonDenominator side v m p 0 probeEnergy broadening 0 hbar pMax ≠ 0 := by
    rw [finiteCutoffContinuumBornDysonDenominator_zero_disorder]
    exact _hclean
  fin_cases i <;> fin_cases j <;>
    simp [finiteCutoffContinuumBornDysonRadialGreenEntryKernel,
      polarFourierZerothAngularKernel_zero, polarFourierFirstCosineAngularKernel_zero,
      bornDysonRadialCoefficients, diracGreenPauliCoefficients,
      finiteCutoffContinuumBornEffectiveEnergy, finiteCutoffContinuumBornEffectiveMass,
      finiteCutoffContinuumBornDysonDenominator_zero_disorder, diracGreenReciprocal_of_ne_zero _hclean,
      finiteCutoffContinuumBornSelfEnergyCoefficient_zero_disorder,
      continuumBornRadialIntegrandOfRegulator, bornSelfEnergyChannelWeightOfRegulator,
      InternalSpace.pauliAxisComponent, spectralParameter, pauliGreenDenominator,
      InternalSpace.pauliZ] <;>
    ring

/-- At zero Born disorder strength, the concrete T-matrix loop is exactly the canonical finite-cutoff
clean radial Green integral with the physical angular/momentum measure attached once. -/
theorem matrixOperator_finiteCutoffContinuumBornDysonGreenLoopMatrix_zero_disorder_eq
    (side : SpectralSide)
    (v m probeEnergy broadening hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
        (finiteCutoffContinuumBornDysonGreenLoopMatrix
          side v m probeEnergy broadening 0 hbar pMax) =
      (((fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ)) •
        finiteCutoffContinuumBornGreenIntegralOfRegulator
          v m probeEnergy (side.regulator broadening) pMax (side.regulator_ne_zero hbroadening) := by
  have hregulator := side.regulator_ne_zero hbroadening
  rw [finiteCutoffContinuumBornGreenIntegralOfRegulator_eq _ _ _ _ _ hregulator,
    ← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)),
    ← map_smul, ← map_smul, ← map_add, ← map_smul]
  congr 1
  have hchannel (channel : DiagonalPauliComponent) :=
    (continuous_continuumBornRadialIntegrandOfRegulator
      channel v m probeEnergy (side.regulator broadening) hregulator).intervalIntegrable
        (μ := MeasureTheory.volume) 0 pMax
  funext i j
  have _hi : IntervalIntegrable
      (fun p : ℝ => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
        side v m probeEnergy broadening 0 hbar pMax 0 p i j) MeasureTheory.volume 0 pMax := by
    simp_rw [finiteCutoffContinuumBornDysonRadialGreenEntryKernel_zero_disorder_zero_radius
      side v m probeEnergy broadening hbar pMax _ i j hbroadening]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((hchannel .scalar).mul_const _).add ((hchannel .z).mul_const _)).const_mul _
  have _hangular := _hi.congr fun {p} _ =>
    finiteCutoffContinuumBornDysonRadialGreenEntryKernel_zero_disorder_zero_radius
      side v m probeEnergy broadening hbar pMax p i j hbroadening
  have _hsum := ((hchannel .scalar).mul_const ((1 : InternalSpace.PauliMatrix) i j)).add
    ((hchannel .z).mul_const (InternalSpace.pauliZ i j))
  have _hscaled : IntervalIntegrable
      (fun p : ℝ => ((2 * Real.pi : ℝ) : ℂ) *
        (continuumBornRadialIntegrandOfRegulator .scalar v m probeEnergy
            (side.regulator broadening) hregulator p * (1 : InternalSpace.PauliMatrix) i j +
         continuumBornRadialIntegrandOfRegulator .z v m probeEnergy
            (side.regulator broadening) hregulator p * InternalSpace.pauliZ i j))
      MeasureTheory.volume 0 pMax := _hsum.const_mul _
  rw [finiteCutoffContinuumBornDysonGreenLoopMatrix_apply_eq_radial_integral
    side v m probeEnergy broadening 0 hbar pMax i j _hi]
  simp_rw [finiteCutoffContinuumBornDysonRadialGreenEntryKernel_zero_disorder_zero_radius
    side v m probeEnergy broadening hbar pMax _ i j hbroadening]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hchannel .scalar).mul_const _) ((hchannel .z).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold finiteCutoffContinuumBornIntegralOfRegulator fullAngleMomentumMeasurePrefactor
  push_cast
  ring

/-- Under the explicit convention `W = n_imp v_imp²`, the quadratic clean-loop coefficient of
the scalar-impurity T-matrix self-energy is exactly the existing finite-cutoff continuum Born
self-energy. The linear mean-potential term `n_imp v_imp I` is not included in this identity. -/
theorem quadraticCleanLoopSelfEnergy_eq_finiteCutoffContinuumBornSelfEnergyOfRegulator
    (impurityDensity impurityStrength : ℝ)
    (side : SpectralSide)
    (v m probeEnergy broadening hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    ((impurityDensity * impurityStrength ^ 2 : ℝ) : ℂ) •
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
          (finiteCutoffContinuumBornDysonGreenLoopMatrix
            side v m probeEnergy broadening 0 hbar pMax) =
      finiteCutoffContinuumBornSelfEnergyOfRegulator
        v m probeEnergy (side.regulator broadening) (impurityDensity * impurityStrength ^ 2) hbar pMax
          (side.regulator_ne_zero hbroadening) := by
  rw [matrixOperator_finiteCutoffContinuumBornDysonGreenLoopMatrix_zero_disorder_eq
    side v m probeEnergy broadening hbar pMax hbroadening]
  rw [finiteCutoffContinuumBornSelfEnergyOfRegulator, smul_smul, ← Complex.ofReal_mul]

/-- At a fixed clean loop the density-linear T-matrix self-energy splits exactly
into the mean potential, continuum Born self-energy and repeated scattering.
Only the inverse shift is required, with no smallness condition. -/
theorem cleanLoopSelfEnergy_eq_mean_add_born_add_rescattering
    (n u : ℝ) (side : SpectralSide) (v m E η hbar : ℝ) [NeZero hbar] (pMax : ℝ) (hη : η ≠ 0) :
    let G := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (finiteCutoffContinuumBornDysonGreenLoopMatrix side v m E η 0 hbar pMax)
    ∀ h : IsUnit (1 - (u : ℂ) • G),
      scalarImpuritySelfEnergy n u G h =
        ((n * u : ℝ) : ℂ) • (1 : DiracHilbert →L[ℂ] DiracHilbert) +
        finiteCutoffContinuumBornSelfEnergyOfRegulator v m E (side.regulator η)
          (n * u ^ 2) hbar pMax (side.regulator_ne_zero hη) +
        ((n * u ^ 2 : ℝ) : ℂ) • (G ^ 2 * scalarImpurityTMatrix (u : ℂ) G h) := by
  intro G h
  rw [← quadraticCleanLoopSelfEnergy_eq_finiteCutoffContinuumBornSelfEnergyOfRegulator
    n u side v m E η hbar pMax hη]
  exact scalarImpuritySelfEnergy_eq_meanPotential_add_quadratic_add_rescattering n u G h

/-- For a fixed clean loop with |u| ‖G‖ ≤ 1/2 the shift is invertible and the
error after subtracting the mean and Born terms is cubic in the strength.
The coefficient depends on the cutoff and regulator through G. -/
theorem norm_cleanLoopSelfEnergy_sub_mean_sub_born_le
    (n u : ℝ) (side : SpectralSide) (v m E η hbar : ℝ) [NeZero hbar] (pMax : ℝ) (hη : η ≠ 0) :
    let G := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (finiteCutoffContinuumBornDysonGreenLoopMatrix side v m E η 0 hbar pMax)
    |u| * ‖G‖ ≤ 1 / 2 →
    ∃ h : IsUnit (1 - (u : ℂ) • G),
      ‖scalarImpuritySelfEnergy n u G h - ((n * u : ℝ) : ℂ) • (1 : DiracHilbert →L[ℂ] DiracHilbert) -
        finiteCutoffContinuumBornSelfEnergyOfRegulator v m E (side.regulator η)
          (n * u ^ 2) hbar pMax (side.regulator_ne_zero hη)‖ ≤
        2 * |n| * ‖G‖ ^ 2 * |u| ^ 3 := by
  intro G hsmall
  have hs : ‖(u : ℂ)‖ * ‖G‖ ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hsmall
  have h : IsUnit (1 - (u : ℂ) • G) := by
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    exact hs.trans_lt (by norm_num)
  refine ⟨h, ?_⟩
  have he := cleanLoopSelfEnergy_eq_mean_add_born_add_rescattering n u side v m E η hbar pMax hη h
  rw [he, add_assoc, add_sub_cancel_left, add_sub_cancel_left, norm_smul]
  have ht := norm_scalarImpurityTMatrix_le_two_mul (u : ℂ) G h hs
  have hg : ‖G ^ 2‖ ≤ ‖G‖ ^ 2 := by rw [pow_two, pow_two]; exact norm_mul_le _ _
  refine (mul_le_mul_of_nonneg_left (norm_mul_le_of_le hg ht) (norm_nonneg _)).trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, Complex.norm_real, Real.norm_eq_abs]
  ring


end

end QuantumTheory.Models.MassiveDirac
