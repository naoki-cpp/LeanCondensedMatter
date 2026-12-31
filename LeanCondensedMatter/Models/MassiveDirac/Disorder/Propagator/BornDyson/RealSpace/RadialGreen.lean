import LeanCondensedMatter.Math.Analysis.Calculus.EntrywiseIntegral
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Transport.Analysis.PolarFourier
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Green.RadialPauli

set_option linter.style.header false

/-!
# Radial real-space Born-Dyson Green function

This module owns the one-dimensional real-space radial Green kernels and their
entrywise and Pauli-coefficient momentum integrals. It proves finite-regulator
continuity and interval integrability, then the exact inversion law under
reversing the signed radial real-space coordinate.

The physical momentum measure and zeroth/first polar Fourier kernels remain
explicit. The two-dimensional real-space Green matrix and its polar-angle
reduction are downstream in `Disorder.Propagator.BornDyson.RealSpace.Green`.
No angular integration beyond these kernels or cutoff/broadening limit is taken.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels

/-- At finite broadening, the radial Born-Dyson scalar coefficient is continuous in radial
momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonScalarCoefficient
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax := by
  have hinv := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax
    hbroadening hdisorder hpMax
  have hrec (p : ℝ) := bornDysonReciprocal_of_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero side v m p 0 probeEnergy broadening
      disorderStrength hbar pMax hbroadening hdisorder hpMax)
  simp only [finiteCutoffContinuumBornDysonScalarCoefficient, hrec]
  exact hinv.mul continuous_const

/-- At finite broadening, every radial Born-Dyson Pauli coefficient is continuous in radial
momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonPauliCoefficient
        axis side v m p 0 probeEnergy broadening disorderStrength hbar pMax := by
  have hinv := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax
    hbroadening hdisorder hpMax
  have hrec (p : ℝ) := bornDysonReciprocal_of_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero side v m p 0 probeEnergy broadening
      disorderStrength hbar pMax hbroadening hdisorder hpMax)
  simp only [finiteCutoffContinuumBornDysonPauliCoefficient, hrec]
  apply hinv.mul
  cases axis
  · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  · exact continuous_const
  · exact continuous_const

/-- Scalar radial momentum kernel for one finite-cutoff Born-Dyson Green-matrix entry. The
physical momentum-measure prefactor remains outside the one-dimensional integral. -/
noncomputable def finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius p : ℝ)
    (i j : Fin 2) : ℂ :=
  let data := finiteCutoffContinuumBornDysonRadialPauliData
    side v m p probeEnergy broadening disorderStrength hbar pMax
  let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
  let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
  (p : ℂ) *
    (!![k0 * (data.scalar + data.z), k1 * data.x;
        k1 * data.x, k0 * (data.scalar - data.z)] : InternalSpace.PauliMatrix) i j

/-- In the finite-broadening finite-cutoff regime, every radial Green entry kernel is
continuous in radial momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (i j : Fin 2) :
    Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonRadialGreenEntryKernel
        side v m probeEnergy broadening disorderStrength hbar pMax radius p i j := by
  have ha :=
    continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
      side v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hb :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      .x side v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hd :=
    continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      .z side v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have harg : Continuous (fun p : ℝ => p * radius / hbar) :=
    (continuous_id.mul continuous_const).div_const _
  have hk0 := (continuous_polarFourierAngularKernel 0).comp harg
  have hk1 := (continuous_polarFourierAngularKernel 1).comp harg
  fin_cases i <;> fin_cases j <;>
    unfold finiteCutoffContinuumBornDysonRadialGreenEntryKernel <;>
    dsimp <;>
    simp only [finiteCutoffContinuumBornDysonRadialPauliData]
  · exact Complex.continuous_ofReal.mul (hk0.mul (ha.add hd))
  · exact Complex.continuous_ofReal.mul (hk1.mul hb)
  · exact Complex.continuous_ofReal.mul (hk1.mul hb)
  · exact Complex.continuous_ofReal.mul (hk0.mul (ha.sub hd))

/-- In the finite-broadening finite-cutoff regime, every radial Green entry kernel is interval
integrable on the regulated radial momentum interval. -/
theorem intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (i j : Fin 2) :
    IntervalIntegrable
      (fun p : ℝ => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
        side v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
      MeasureTheory.volume 0 pMax :=
  (continuous_finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax i j).intervalIntegrable 0 pMax

/-- One-dimensional radial-kernel representation of the finite-cutoff Born-Dyson Green matrix on
the positive real-space radial axis. The diagonal channels carry the zeroth angular kernel, while
the off-diagonal in-plane channel carries the first-cosine kernel. As in the polar transform, a
nonintegrable entry is extended by zero. At finite width the entrywise integrability theorem
above gives its actual integral. -/
noncomputable def finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) : InternalSpace.PauliMatrix :=
  fun i j =>
    (momentumMeasurePrefactor hbar : ℂ) *
      polarIntegral pMax fun p =>
        finiteCutoffContinuumBornDysonRadialGreenEntryKernel
          side v m probeEnergy broadening disorderStrength hbar pMax radius p i j

/-- Scalar Pauli coefficient of the positive-axis radial Born-Dyson Green matrix. -/
noncomputable def finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) : ℂ :=
  InternalSpace.pauliScalarCoefficient
    (finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      side v m probeEnergy broadening disorderStrength hbar pMax radius)

/-- Axis-indexed Pauli coefficient of the positive-axis radial Born-Dyson Green matrix. -/
noncomputable def finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) : ℂ :=
  InternalSpace.pauliVectorCoefficient
    (finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      side v m probeEnergy broadening disorderStrength hbar pMax radius) axis

/-- The symmetric off-diagonal entries of the radial Green matrix imply that
its Pauli-y coefficient vanishes on the radial axis for either spectral side. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_y_eq_zero
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        .y side v m probeEnergy broadening disorderStrength hbar pMax radius = 0 := by
  simp [finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient,
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix,
    finiteCutoffContinuumBornDysonRadialGreenEntryKernel,
    InternalSpace.pauliVectorCoefficient_eq_entries]

/-- Pointwise scalar Pauli kernel of the positive-axis radial Born-Dyson Green integrand. -/
noncomputable def finiteCutoffContinuumBornDysonRadialGreenScalarKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius p : ℝ) : ℂ :=
  let data := finiteCutoffContinuumBornDysonRadialPauliData
    side v m p probeEnergy broadening disorderStrength hbar pMax
  let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
  (p : ℂ) * (k0 * data.scalar)

/-- Pointwise Pauli-vector kernel of the positive-axis radial Born-Dyson Green integrand. -/
noncomputable def finiteCutoffContinuumBornDysonRadialGreenPauliKernel
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius p : ℝ) : ℂ :=
  let data := finiteCutoffContinuumBornDysonRadialPauliData
    side v m p probeEnergy broadening disorderStrength hbar pMax
  let k0 := polarFourierAngularKernel 0 (p * radius / hbar)
  let k1 := polarFourierAngularKernel 1 (p * radius / hbar)
  match axis with
  | .x => (p : ℂ) * (k1 * data.x)
  | .y => 0
  | .z => (p : ℂ) * (k0 * data.z)

/-- The scalar radial kernel is integrable on the regulated momentum window. -/
theorem intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenScalarKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p =>
      finiteCutoffContinuumBornDysonRadialGreenScalarKernel
        side v m probeEnergy broadening disorderStrength hbar pMax radius p)
      MeasureTheory.volume 0 pMax := by
  have ha := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have harg : Continuous (fun p : ℝ => p * radius / hbar) :=
    (continuous_id.mul continuous_const).div_const _
  have hk := (continuous_polarFourierAngularKernel 0).comp harg
  exact (Complex.continuous_ofReal.mul (hk.mul ha)).intervalIntegrable _ _

/-- All three Pauli channels are integrable at fixed nonzero broadening. -/
theorem intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenPauliKernel
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p =>
      finiteCutoffContinuumBornDysonRadialGreenPauliKernel
        axis side v m probeEnergy broadening disorderStrength hbar pMax radius p)
      MeasureTheory.volume 0 pMax := by
  have ha := continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
    axis side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have harg : Continuous (fun p : ℝ => p * radius / hbar) :=
    (continuous_id.mul continuous_const).div_const _
  have hk (n : ℕ) := (continuous_polarFourierAngularKernel n).comp harg
  cases axis
  · exact (Complex.continuous_ofReal.mul ((hk 1).mul ha)).intervalIntegrable _ _
  · exact intervalIntegrable_const
  · exact (Complex.continuous_ofReal.mul ((hk 0).mul ha)).intervalIntegrable _ _

/-- The pointwise radial Green entry kernel has exactly the scalar coefficient carried by the
zeroth angular Fourier channel. -/
theorem finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliScalarCoefficient
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius p : ℝ) :
    InternalSpace.pauliScalarCoefficient
        (fun i j =>
          finiteCutoffContinuumBornDysonRadialGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius p i j) =
      finiteCutoffContinuumBornDysonRadialGreenScalarKernel
        side v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  refine (InternalSpace.pauliScalarCoefficient_eq_entries
    (fun i j => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius p i j)).trans ?_
  simp [finiteCutoffContinuumBornDysonRadialGreenEntryKernel,
    finiteCutoffContinuumBornDysonRadialGreenScalarKernel]
  ring

/-- The pointwise radial Green entry kernel carries the first angular Fourier channel in the
in-plane x component, no y component on the radial axis, and the zeroth channel in z. -/
theorem finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliVectorCoefficient
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius p : ℝ) :
    InternalSpace.pauliVectorCoefficient
        (fun i j =>
          finiteCutoffContinuumBornDysonRadialGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius p i j) axis =
      finiteCutoffContinuumBornDysonRadialGreenPauliKernel
        axis side v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  refine (InternalSpace.pauliVectorCoefficient_eq_entries
    (fun i j => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius p i j) axis).trans ?_
  cases axis <;>
    simp [finiteCutoffContinuumBornDysonRadialGreenEntryKernel,
      finiteCutoffContinuumBornDysonRadialGreenPauliKernel]
  ring

/-- Each entry of the radial Born-Dyson Green matrix is the physical momentum-measure prefactor
times the integral of its scalar radial kernel. -/
theorem finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_apply_eq_entryKernel_integral
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (i j : Fin 2)
    (hi : IntervalIntegrable (fun p => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius p i j) MeasureTheory.volume 0 pMax) :
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax radius i j =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRadialGreenEntryKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius p i j := by
  rw [finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix, polarIntegral_eq_integral hi]

/-- In the finite-broadening finite-cutoff regime, the radial Green scalar coefficient is the momentum
measure prefactor times the integral of its explicit pointwise Pauli scalar kernel. -/
theorem finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_radialKernel_integral
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRadialGreenScalarKernel
            side v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  have hi := intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient]
  unfold finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
  have hentry (i j : Fin 2) := polarIntegral_eq_integral (hi i j)
  simp only [hentry]
  exact LinearMap.prefactor_entrywise_intervalIntegral
    (L := InternalSpace.pauliScalarCoefficient)
    (prefactor := (((momentumMeasurePrefactor hbar : ℝ) : ℂ)))
    (kernel := fun p i j => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
    (hkernel := hi)
    (hpoint := fun p => finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliScalarCoefficient
      side v m probeEnergy broadening disorderStrength hbar pMax radius p)

/-- In the finite-broadening finite-cutoff regime, every radial Green Pauli component is the momentum
measure prefactor times the integral of its explicit pointwise Pauli-vector kernel. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
    (axis : InternalSpace.PauliAxis) (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient
        axis side v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRadialGreenPauliKernel
            axis side v m probeEnergy broadening disorderStrength hbar pMax radius p := by
  have hi := intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenEntryKernel
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient]
  unfold finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
  have hentry (i j : Fin 2) := polarIntegral_eq_integral (hi i j)
  simp only [hentry]
  exact LinearMap.prefactor_entrywise_intervalIntegral
    (L := (LinearMap.proj axis).comp InternalSpace.pauliVectorCoefficient)
    (prefactor := (((momentumMeasurePrefactor hbar : ℝ) : ℂ)))
    (kernel := fun p i j => finiteCutoffContinuumBornDysonRadialGreenEntryKernel
      side v m probeEnergy broadening disorderStrength hbar pMax radius p i j)
    (hkernel := hi)
    (hpoint := fun p => finiteCutoffContinuumBornDysonRadialGreenEntryKernel_pauliVectorCoefficient
      axis side v m probeEnergy broadening disorderStrength hbar pMax radius p)

/-- Reversing the radial real-space coordinate conjugates the massive-Dirac Green matrix by
`σ_z`. The diagonal zeroth-harmonic channels are even, while the off-diagonal first-harmonic
channel is odd. -/
theorem finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_neg_radius
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) :
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax (-radius) =
      InternalSpace.pauliZ *
        finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
          side v m probeEnergy broadening disorderStrength hbar pMax radius *
        InternalSpace.pauliZ := by
  have harg (p : ℝ) : p * (-radius) / hbar = -(p * radius / hbar) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [InternalSpace.pauliZ, InternalSpace.pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two,
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix,
      finiteCutoffContinuumBornDysonRadialGreenEntryKernel, harg,
      polarFourierAngularKernel_neg, pow_zero, pow_one, one_mul, neg_one_mul] <;>
    simp

end

end QuantumTheory.Models.MassiveDirac
