import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Transport.Analysis.PolarFourierShell
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CurrentGradient
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RadialHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.DysonShift
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import LeanCondensedMatter.Math.Analysis.Lorentzian.SingleResolvent
import LeanCondensedMatter.Math.Analysis.Lorentzian.Radial
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryTransverseWeakDisorder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Transport.Analysis.CutoffPlancherel
import LeanCondensedMatter.Transport.Analysis.PolarFourier
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

set_option linter.style.header false

/-!
# In-plane Gaussian-crossed current: scalar Green difference and K2 remainder

For the *physical* source/Pauli in-plane crossed-current coefficients,
the transverse Pauli channel and the sum of the diagonal Pauli channels
have only the zeroth Fourier harmonic. Their RA two-propagator kernels
are therefore exact multiples of F_R(r) - F_A(r), after multiplication
by the physical spectral-center difference.

The traceless diagonal combination has an independent second-harmonic
K2 kernel, already evaluated to a resolvent-difference moment in
`RadialHarmonics`. It remains as a *specific nonzero-regulator residual*,
not an assumed vanishing term. Together with `CurrentGradient`,
this accounts for every radial-axis scalar/Pauli current component
without postulating [Ado et al., Eq. (14)](https://arxiv.org/pdf/1504.03658#page=4).
Here K2 denotes the second angular Fourier coefficient `−2π J₂` by
[DLMF 10.9.2](https://dlmf.nist.gov/10.9.E2), not the modified Bessel function.
The shell variable `v²p² − Re D₀` and its width `Im D₀` both have units of energy squared.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open DiskGrid
open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory Filter
open scoped Interval

private theorem intervalIntegrable_gaussianCrossed_K0
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p : ℝ =>
          (p : ℂ) * polarFourierAngularKernel 0 (p * radius / hbar) *
            ((finiteCutoffContinuumBornDysonDenominator
              .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
             (finiteCutoffContinuumBornDysonDenominator
              .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)) volume 0 pMax := by
  have harg : Continuous (fun p : ℝ => p * radius / hbar) := by fun_prop
  have hk0 := (continuous_polarFourierAngularKernel 0).comp harg
  have hc (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  exact ((Complex.continuous_ofReal.mul hk0).mul
    ((hc .retarded).sub (hc .advanced))).intervalIntegrable (μ := volume) 0 pMax

/-- The difference of the *actual* two finite-cutoff R/A scalar
Green generators is the physical, first-free K0 Fourier resolvent
difference. The interval integral is finite and its subtraction uses
proved continuity (rather than an improper-integral manipulation). -/
private theorem gaussianCrossed_GreenGenerator_sub_eq_K0_integral
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        .retarded v m probeEnergy broadening disorderStrength hbar pMax radius -
      finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        .advanced v m probeEnergy broadening disorderStrength hbar pMax radius =
      (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) * polarFourierAngularKernel 0 (p * radius / hbar) *
            ((finiteCutoffContinuumBornDysonDenominator
              .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
             (finiteCutoffContinuumBornDysonDenominator
              .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) := by
  have harg : Continuous (fun p : ℝ => p * radius / hbar) := by fun_prop
  have hk0 := (continuous_polarFourierAngularKernel 0).comp harg
  have _hi := intervalIntegrable_gaussianCrossed_K0 v m probeEnergy broadening disorderStrength
    hbar pMax radius hbroadening hdisorder hpMax
  have _hside (s : SpectralSide) :=
    (Complex.continuous_ofReal.fun_mul
      (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
        s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)).fun_mul hk0
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator, radialGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  rw [← mul_sub]
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  rw [finiteCutoffContinuumBornDyson_integral_radial_weight_mul_inv_sub
    v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * radius / hbar))
    (Complex.continuous_ofReal.mul hk0)]
  apply congrArg₂ (fun a b : ℂ => a - b)
  all_goals
    apply intervalIntegral.integral_congr
    intro p _
    ring

/-- General K0 spectral-gap bridge. This reduces an *actual finite*
current integral to the physical scalar Green difference, assuming
the pointwise kernel is a fixed spectral coefficient times the
R/A single-resolvent difference. -/
private theorem gaussianCrossed_K0_current_gap_eq_Green_difference
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax)
    (coeff : ℂ) (kernel : ℝ → ℂ) (_hkernel : Continuous kernel)
    (hpoint : ∀ p : ℝ,
      finiteCutoffContinuumBornDysonRACenterDifference
          v m probeEnergy broadening disorderStrength hbar pMax * kernel p =
        coeff * ((p : ℂ) *
          polarFourierAngularKernel 0 (p * radius / hbar) *
          ((finiteCutoffContinuumBornDysonDenominator
            .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
           (finiteCutoffContinuumBornDysonDenominator
            .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹))) :
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax, kernel p) =
      coeff *
        (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax radius -
         finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax radius) := by
  have _hi := intervalIntegrable_gaussianCrossed_K0 v m probeEnergy broadening disorderStrength
    hbar pMax radius hbroadening hdisorder hpMax
  have _hik := _hkernel.intervalIntegrable (μ := volume) 0 pMax
  rw [gaussianCrossed_GreenGenerator_sub_eq_K0_integral
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  calc
    _ = (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          finiteCutoffContinuumBornDysonRACenterDifference
            v m probeEnergy broadening disorderStrength hbar pMax * kernel p := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = _ := by
      simp_rw [hpoint]
      rw [intervalIntegral.integral_const_mul]
      ring

/-- Exact physical in-plane *transverse* crossed-current coefficient:
the off-diagonal K0 term is the Green R/A difference, with the
energy-mass antisymmetric coefficient and correct Pauli phase. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedInPlaneTransverse_gap_eq_Green_difference
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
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
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius =
      (-Complex.I * (eR * mA - eA * mR) * factor) *
        (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax radius -
         finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax radius) := by
  dsimp only
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  apply gaussianCrossed_K0_current_gap_eq_Green_difference
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  · exact continuous_finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
      .x 1 v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  intro p
  have hgap := finiteCutoffContinuumBornDysonRACenterDifference_mul_inv_product
    v m probeEnergy broadening disorderStrength hbar pMax p
    hbroadening hdisorder hpMax
  simp only [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient,
    InternalSpace.pauliAxisComponent]
  have hinv (s : SpectralSide) := diracGreenReciprocal_of_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero s v m p 0 probeEnergy broadening
      disorderStrength hbar pMax hbroadening hdisorder hpMax)
  simp only [hinv]
  rw [← hgap]
  push_cast
  ring

/-- Along the radial x-axis the AR current consists of the transposed RA block
in the zeroth harmonic and a traceless diagonal second harmonic. The latter
does not contribute to either transverse component at any separation. -/
theorem gaussianCrossed_inPlaneKernel_eq_transpose_add_quadrupole
    (i j : Fin 2) (v m E η W hbar P r p : ℝ) [NeZero hbar] :
    let R := finiteCutoffContinuumBornDysonRadialPauliData .retarded v m p E η W hbar P
    let A := finiteCutoffContinuumBornDysonRadialPauliData .advanced v m p E η W hbar P
    let c := InternalSpace.pauliSandwichInPlaneCoefficients R.1 A.1 (R.2 .z) (A.2 .z)
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel
        (InternalSpace.inPlanePauliAxis i) j v m E η W hbar P r p =
      (p : ℂ) * finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W hbar P *
        (polarFourierAngularKernel 0 (p * r / hbar) * Matrix.planarRotationBlock c j i +
          polarFourierAngularKernel 2 (p * r / hbar) * (A.2 .x * R.2 .x) *
            (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  intro R A c
  have hswap : Matrix.planarRotationBlock
      (InternalSpace.pauliSandwichInPlaneCoefficients A.1 R.1 (A.2 .z) (R.2 .z)) i j =
      Matrix.planarRotationBlock c j i := by
    rw [InternalSpace.pauliSandwichInPlane_swap]
    rfl
  rw [← hswap]
  fin_cases i <;> fin_cases j <;>
    simp [InternalSpace.inPlanePauliAxis,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliKernel,
      Matrix.planarRotationBlock, InternalSpace.pauliSandwichInPlaneCoefficients, A, R] <;> ring

/-- At coincident sites K₀(0) = 2π and K₂(0) = 0. The AR Fourier current with
one disorder line is the transposed RA rung times the longitudinal dressing.
The undivided identity also holds at zero disorder. -/
theorem disorder_mul_gaussianCrossed_inPlaneCurrent_origin
    (i j : Fin 2) (v m E η W hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax : ℝ) (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ pMax) :
    (W : ℂ) * finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
        (InternalSpace.inPlanePauliAxis i) j v m E η W hbar pMax 0 =
      finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W hbar pMax *
        finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient
          j i v m E η W hbar pMax := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_eq_radialKernel_integral
    (InternalSpace.inPlanePauliAxis i) j v m E η W hbar pMax 0 hη hW hP,
    finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungCoefficient_eq_integral
      j i v m E η W hbar pMax hη hW hP]
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  have hk := gaussianCrossed_inPlaneKernel_eq_transpose_add_quadrupole i j v m E η W hbar pMax 0 p
  dsimp only at hk ⊢
  rw [hk]
  fin_cases i <;> fin_cases j <;>
    simp [finiteCutoffContinuumBornDysonRadialPauliData,
      finiteCutoffContinuumBornDysonRetardedAdvancedCurrentRungRadialIntegrand,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularCoefficient,
      finiteCutoffContinuumBornDysonRetardedAdvancedAngularRungVector,
      weightedMomentumMeasurePrefactor, InternalSpace.integratedPauliSandwichCoefficients] <;> ring

/-- At the origin the x component of the reversed-minus-original y current is bounded
in the *ordered* metallic limit: it tends to an explicit signed constant. Thus one power
of `W` suppresses this orientation error even though the unscaled correction generally
does **not** tend to zero. The two x/y signs are the transpose and the odd y vertex;
there is no assertion at nonzero separation, or after the position integral. -/
theorem gaussianCrossed_origin_signedOrientation_ordered_limit
    (v m E hbar pMax : ℝ) [NeZero hbar] (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ pMax)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let J := fun η W : ℝ => finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      (_hbar_ne := ⟨hh⟩) 1 v m E η W hbar pMax 0
    let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
    let B : ℂ := ((Real.pi * fullAngleMomentumMeasurePrefactor hbar * E * m /
      (v ^ 2 * (E ^ 2 + m ^ 2)) : ℝ) : ℂ)
    ∃ δ : ℝ → ℂ, (∀ᶠ W in l, Tendsto (fun η =>
      InternalSpace.pauliVectorCoefficient (-(J η W).transpose - J η W) .x) l (nhds (δ W))) ∧
      Tendsto δ l (nhds (-2 * (1 - κ)⁻¹ * B)) ∧
      Tendsto (fun W : ℝ => (W : ℂ) * δ W) l (nhds 0) := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero hbar := ⟨hh⟩
  intro l J κ B
  let R := fun η W : ℝ => finiteCutoffContinuumBornDysonCurrentRungVector v m E η W hbar pMax
  let Rb := fun W : ℝ => finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
    v m E W hbar pMax
  have hl : l ≤ nhds 0 := inf_le_left
  have hR := tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
    v m E hbar pMax hv hh hmetal hcut
  have hRx : Tendsto (fun W => Rb W 0) l (nhds κ) := by
    simpa only [Rb, l, κ, Matrix.cons_val_zero, Matrix.cons_val_one] using
      tendsto_pi_nhds.mp hR 0
  have hQ : Tendsto (fun W : ℝ => Rb W 1 / (W : ℂ)) l (nhds B) :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
      v m E hbar pMax hv hh hmetal hcut
  have hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have hden : Tendsto (fun W => (1 : ℂ) - Rb W 0) l (nhds (1 - κ)) :=
    tendsto_const_nhds.sub hRx
  have hren : Tendsto (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
      v m E W hbar pMax) l (nhds 0) := by
    have h : ContinuousAt (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
        v m E W hbar pMax) 0 := by
      unfold finiteCutoffContinuumBornBoundaryRealRenormalization
      fun_prop
    simpa [finiteCutoffContinuumBornBoundaryRealRenormalization] using h.tendsto.mono_left hl
  have hcoord (η W : ℝ) :
      InternalSpace.pauliVectorCoefficient (-(J η W).transpose - J η W) .x =
        -2 * finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
          .x 1 v m E η W hbar pMax 0 := by
    change _ = -2 * InternalSpace.pauliVectorCoefficient (J η W) .x
    simp only [InternalSpace.pauliVectorCoefficient_eq_entries, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.transpose_apply]
    ring
  let Q := fun W : ℝ => if _h : W = 0 then B else Rb W 1 / (W : ℂ)
  have hQc : Tendsto Q l (nhds B) := by
    apply hQ.congr'
    refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
    intro W hW
    have hn : W ≠ 0 := (show 0 < W from hW).ne'
    simp only [Q, dite_eq_right hn]
  have hδ := ((tendsto_longitudinalLadderFactor hRx hk).const_mul (-2) |>.mul hQc)
  refine ⟨_, ?_, hδ, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hk,
      hren.eventually (Iio_mem_nhds zero_lt_one)] with W hW hd hr
    have hWp : 0 < W := hW
    have hWc : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWp.ne'
    let regime : FixedCutoffMetallicBornRegime := ⟨v, m, E, W, hbar, pMax, hP, hv, hh, hWp, hmetal, hcut⟩
    have hrung : Tendsto (fun η => R η W) l (nhds (Rb W)) :=
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
        regime hr
    have hf := tendsto_longitudinalLadderFactor (tendsto_pi_nhds.mp hrung 0) hd
    have hy := (tendsto_pi_nhds.mp hrung 1).div_const (W : ℂ)
    have hval : Q W = Rb W 1 / (W : ℂ) := by simp only [Q, dite_eq_right hWp.ne']
    change Tendsto _ l (nhds (-2 * longitudinalLadderFactor (Rb W 0) * Q W))
    rw [hval, longitudinalLadderFactor, ite_eq_left hd]
    apply ((hf.const_mul (-2)).mul hy).congr'
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [hcoord]
    have he := disorder_mul_gaussianCrossed_inPlaneCurrent_origin 0 1
      v m E η W hbar pMax (ne_of_gt hη) hWp.le hP
    change (W : ℂ) * finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 1 v m E η W hbar pMax 0 = longitudinalLadderFactor (R η W 0) * R η W 1 at he
    have hj := (eq_div_iff hWc).mpr ((mul_comm _ (W : ℂ)).trans he)
    rw [hj]
    ring
  have hw : Tendsto (fun W : ℝ => (W : ℂ)) l (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left hl
  simpa only [zero_mul] using hw.mul hδ

/-- Physical diagonal source-x and source-y Pauli trace: the K0
part of the full current is an *exact* Green-generator difference.
The traceless diagonal K2 harmonic is independent and is not silently
dropped as an assumed vanishing residual. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedInPlaneTrace_gap_eq_Green_difference
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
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
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax * (jxx + jyy) =
      (2 * (eA * eR - mA * mR) * factor) *
        (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .retarded v m probeEnergy broadening disorderStrength hbar pMax radius -
         finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          .advanced v m probeEnergy broadening disorderStrength hbar pMax radius) := by
  dsimp only
  let factor : ℂ := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let advanced (p : ℝ) :=
    finiteCutoffContinuumBornDysonRadialPauliData
      .advanced v m p probeEnergy broadening disorderStrength hbar pMax
  let retarded (p : ℝ) :=
    finiteCutoffContinuumBornDysonRadialPauliData
      .retarded v m p probeEnergy broadening disorderStrength hbar pMax
  have hx (side : SpectralSide) := continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
    .x side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hi2 : IntervalIntegrable (fun p : ℝ =>
      2 * (p : ℂ) * (polarFourierAngularKernel 2 (p * radius / hbar) *
        (((advanced p).2 .x) * ((retarded p).2 .x) * factor))) volume 0 pMax :=
    ((Complex.continuous_ofReal.const_mul (2 : ℂ)).mul
      (((continuous_polarFourierAngularKernel 2).comp (by fun_prop)).mul
        (((hx .advanced).mul (hx .retarded)).mul_const factor))).intervalIntegrable _ _
  have hdiag := (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).1
  dsimp only at hdiag
  rw [hdiag]
  apply gaussianCrossed_K0_current_gap_eq_Green_difference
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  · have hs (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonScalarCoefficient_radial
      s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hz (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonPauliCoefficient_radial
      .z s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hk0 : Continuous (fun p : ℝ => polarFourierAngularKernel 0 (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel 0).comp (by fun_prop)
    exact (Complex.continuous_ofReal.const_mul (2 : ℂ)).mul
      (hk0.mul ((((hs .advanced).mul (hs .retarded)).sub
        ((hz .advanced).mul (hz .retarded))).mul_const factor))
  intro p
  have hgap := finiteCutoffContinuumBornDysonRACenterDifference_mul_inv_product
    v m probeEnergy broadening disorderStrength hbar pMax p
    hbroadening hdisorder hpMax
  dsimp [factor, advanced, retarded, finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient,
    InternalSpace.pauliAxisComponent]
  have hinv (s : SpectralSide) := diracGreenReciprocal_of_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero s v m p 0 probeEnergy broadening
      disorderStrength hbar pMax hbroadening hdisorder hpMax)
  simp only [hinv]
  rw [← hgap]
  ring


/-- **Physical traceless K2 current = radial Green Hessian.**
At any finite momentum cutoff and nonzero external broadening, the
retarded/advanced center-difference-weighted difference of the two
diagonal Gaussian-crossed current components is exactly the traceless
Hessian of the actual scalar Dyson Green generators. The radius is
multiplied rather than divided, so this also holds at the origin.

In particular, the anisotropic K2 current is *part* of the physical
matrix-gradient relation; it is not assumed to vanish or be subleading.
No disorder/broadening/UV/radius limit is taken. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedInPlaneK2_gap_eq_tracelessHessian
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    let gap := finiteCutoffContinuumBornDysonRACenterDifference
      v m probeEnergy broadening disorderStrength hbar pMax
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      (_hbar_ne := ⟨hhbar⟩) .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      (_hbar_ne := ⟨hhbar⟩) .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    let FR := fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
      (_hbar_ne := ⟨hhbar⟩) .retarded v m probeEnergy broadening disorderStrength hbar pMax r
    let FA := fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
      (_hbar_ne := ⟨hhbar⟩) .advanced v m probeEnergy broadening disorderStrength hbar pMax r
    have _hd (s : SpectralSide) := differentiableAt_deriv_bornDysonRadialGenerator s v m
      probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    (radius : ℂ) * gap * (jxx - jyy) =
      -2 * (v : ℂ) ^ 2 * factor * (hbar : ℂ) ^ 2 *
        ((radius : ℂ) * (deriv (deriv FR) radius - deriv (deriv FA) radius) -
          (deriv FR radius - deriv FA radius)) := by
  letI : NeZero hbar := ⟨hhbar⟩
  dsimp only
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let gap := finiteCutoffContinuumBornDysonRACenterDifference
    v m probeEnergy broadening disorderStrength hbar pMax
  let j := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius -
    finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
  let k2 : ℝ → ℂ := fun p =>
    polarFourierAngularKernel 2 (p * radius / hbar)
  let invR : ℝ → ℂ := fun p =>
    (finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
  let invA : ℝ → ℂ := fun p =>
    (finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹
  have hweight : Continuous (fun p : ℝ => (p : ℂ) ^ 3 * k2 p) :=
    (Complex.continuous_ofReal.pow 3).mul
      ((continuous_polarFourierAngularKernel 2).comp (by fun_prop))
  have hInv (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hR := (hweight.mul (hInv .retarded)).intervalIntegrable (μ := volume) 0 pMax
  have _hA := (hweight.mul (hInv .advanced)).intervalIntegrable (μ := volume) 0 pMax
  have _hsub := (hweight.mul ((hInv .retarded).sub (hInv .advanced))).intervalIntegrable
    (μ := volume) 0 pMax
  let momentR : ℂ := ∫ p in (0 : ℝ)..pMax, (p : ℂ) ^ 3 * k2 p * invR p
  let momentA : ℂ := ∫ p in (0 : ℝ)..pMax, (p : ℂ) ^ 3 * k2 p * invA p
  have _hi0 (a : ℂ) : IntervalIntegrable (fun p : ℝ =>
      2 * (p : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ)) *
        (a * factor) * (invR p - invA p)) volume 0 pMax := by
    have hk : Continuous (fun p : ℝ => (((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ))) := by
      simpa only [Function.comp_def, polarFourierAngularKernel_eq_besselJ, Nat.cast_zero,
        pow_zero, mul_one] using
        (continuous_polarFourierAngularKernel 0).comp
          (show Continuous (fun p : ℝ => p * radius / hbar) by fun_prop)
    exact ((((Complex.continuous_ofReal.const_mul (2 : ℂ)).mul hk).mul_const
      (a * factor)).mul ((hInv .retarded).sub (hInv .advanced))).intervalIntegrable _ _
  have _hi2 : IntervalIntegrable (fun p : ℝ =>
      2 * (p : ℂ) * (-(((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 2 ((p * radius / hbar : ℝ) : ℂ))) *
        (((v * p : ℝ) : ℂ) ^ 2 * factor) * (invR p - invA p)) volume 0 pMax := by
    have hk : Continuous (fun p : ℝ => -(((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 2 ((p * radius / hbar : ℝ) : ℂ))) := by
      simpa only [Function.comp_def, polarFourierAngularKernel_eq_besselJ, Nat.cast_ofNat,
        Complex.I_sq, mul_neg_one, neg_mul] using
        (continuous_polarFourierAngularKernel 2).comp
          (show Continuous (fun p : ℝ => p * radius / hbar) by fun_prop)
    apply Continuous.intervalIntegrable
    exact (((Complex.continuous_ofReal.const_mul (2 : ℂ)).mul hk).mul
      (by fun_prop)).mul ((hInv .retarded).sub (hInv .advanced))
  have hiK : IntervalIntegrable (fun p : ℝ =>
      2 * (p : ℂ) * k2 p * (((v * p : ℝ) : ℂ) ^ 2 * factor) * (invR p - invA p))
      volume 0 pMax := by
    simpa only [k2, polarFourierAngularKernel_eq_besselJ, Nat.cast_ofNat, Complex.I_sq,
      mul_neg_one, neg_mul] using _hi2
  have _hiLeft := hiK.const_mul measure
  have _hiRight := _hsub.const_mul (2 * (v : ℂ) ^ 2 * factor * measure)
  have hk2 := (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_spectral_difference
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax).2
  have hraw : gap * j = measure * ∫ p in (0 : ℝ)..pMax,
      (2 * (p : ℂ) * k2 p * ((((v * p : ℝ) : ℂ) ^ 2) * factor)) *
        (invR p - invA p) := by
    refine hk2.trans ?_
    apply congrArg (fun z : ℂ => measure * z)
    apply intervalIntegral.integral_congr
    intro p _
    change (2 * (p : ℂ) * (-(((2 * Real.pi : ℝ) : ℂ) *
        Complex.besselJ 2 ((p * radius / hbar : ℝ) : ℂ))) *
        ((((v * p : ℝ) : ℂ) ^ 2) * factor)) * (invR p - invA p) =
      (2 * (p : ℂ) * k2 p * ((((v * p : ℝ) : ℂ) ^ 2) * factor)) * (invR p - invA p)
    simp only [k2, polarFourierAngularKernel_eq_besselJ, Nat.cast_ofNat, Complex.I_sq, mul_neg_one, neg_mul]
  have hsplit :
      (∫ p in (0 : ℝ)..pMax, (p : ℂ) ^ 3 * k2 p * (invR p - invA p)) =
        momentR - momentA :=
    finiteCutoffContinuumBornDyson_integral_radial_weight_mul_inv_sub
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
      (fun p : ℝ => (p : ℂ) ^ 3 * k2 p)
      hweight
  have hk : gap * j = 2 * (v : ℂ) ^ 2 * factor * measure * (momentR - momentA) := by
    rw [hraw, ← hsplit, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only
    push_cast
    ring
  have hR := finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_tracelessHessian
    .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
    hhbar hbroadening hdisorder hpMax
  have hA := finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_tracelessHessian
    .advanced v m probeEnergy broadening disorderStrength hbar pMax radius
    hhbar hbroadening hdisorder hpMax
  linear_combination (radius : ℂ) * hk + 2 * (v : ℂ) ^ 2 * factor * (hR - hA)

/-- The *actual* R/A Dyson propagator product at finite broadening is a
real radial Lorentzian denominator. The spectral center and width are
defined by the real/imaginary parts of the retarded Dyson denominator
at zero momentum, not by postulating clean or renormalized parameters. -/
private theorem gaussianCrossed_radialRAProduct_eq_realLorentzian
    (v m probeEnergy broadening disorderStrength hbar pMax p : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) :
    let D0 := finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax =
      (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ) := by
  dsimp only
  let D0 := finiteCutoffContinuumBornDysonDenominator
    .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
  let D := finiteCutoffContinuumBornDysonDenominator
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
  have hradial : D = D0 - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) := by
    dsimp [D, D0]
    unfold finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
    push_cast
    ring
  have hstar : star D =
      finiteCutoffContinuumBornDysonDenominator
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax := by
    dsimp [D]
    simpa [SpectralSide.opposite] using
      (star_finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
        hbroadening)
  calc
    _ = D * star D := by
      rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct,
        ← hstar]
    _ = (Complex.normSq D : ℂ) := by
      simpa using (Complex.mul_conj D)
    _ = _ := by
      rw [hradial, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      push_cast
      ring

private theorem intervalIntegrable_gaussianCrossed_K2
    (v radius hbar a b : ℝ) [_hbar_ne : NeZero hbar] (z : ℂ) (hab : a ≤ b)
    (hn : ∀ p ∈ Set.Icc a b, (((z.re - v ^ 2 * p ^ 2) ^ 2 + z.im ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar) *
      (((z.re - v ^ 2 * p ^ 2) ^ 2 + z.im ^ 2 : ℝ) : ℂ)⁻¹) volume a b := by
  have hc : Continuous (fun p : ℝ => (((z.re - v ^ 2 * p ^ 2) ^ 2 + z.im ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 2 (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel 2).comp (by fun_prop)
  have hw := ((Complex.continuous_ofReal.pow 3).mul hk).intervalIntegrable (μ := volume) a b
  exact hw.mul_continuousOn (hc.continuousOn.inv₀ (by rw [Set.uIcc_of_le hab]; exact hn))

private theorem gaussianCrossed_K2_offShell_ne_zero
    (v a b δ : ℝ) (z : ℂ) (hδ : 0 < δ)
    (hsep : ∀ p ∈ Set.Icc a b, δ ≤ |z.re - v ^ 2 * p ^ 2|)
    (p : ℝ) (hp : p ∈ Set.Icc a b) :
    (((z.re - v ^ 2 * p ^ 2) ^ 2 + z.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp (hδ.trans_le (hsep p hp)))) (sq_nonneg _)).ne'

/-- The *physical* finite-broadening Gaussian-crossed K2 current is a
nonconstant Bessel-weighted **real Lorentzian radial integral**. The
effective center and width retain the actual cutoff-dependent Born-Dyson
self energy. This is the form needed before any on-shell concentration
argument; it does not silently take a regulator/disorder limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedInPlaneK2_eq_realLorentzian
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    let D0 := finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let measure := (((momentumMeasurePrefactor hbar : ℝ) : ℂ))
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    jxx - jyy =
      (2 * measure * (v : ℂ) ^ 2 * factor) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 3 *
            polarFourierAngularKernel 2 (p * radius / hbar) *
            (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ)⁻¹ := by
  dsimp only
  let D0 := finiteCutoffContinuumBornDysonDenominator
    .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
  let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
    v m probeEnergy broadening disorderStrength hbar pMax
  let measure : ℂ := ((momentumMeasurePrefactor hbar : ℝ) : ℂ)
  have hne (p : ℝ) : (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← gaussianCrossed_radialRAProduct_eq_realLorentzian
      v m probeEnergy broadening disorderStrength hbar pMax p hbroadening]
    exact finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
      v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hi := intervalIntegrable_gaussianCrossed_K2 v radius hbar 0 pMax D0 hpMax (fun p _ => hne p)
  have hprod := continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
    v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
    (continuous_polarFourierAngularKernel n).comp (by fun_prop)
  have _hkernel₀ (a : ℂ) := ((Complex.continuous_ofReal.const_mul (2 : ℂ)).fun_mul
    ((hk 0).fun_mul ((hprod.mul_const a).mul_const factor))).intervalIntegrable (μ := volume) 0 pMax
  have _hkernel₂ := ((Complex.continuous_ofReal.const_mul (2 : ℂ)).fun_mul
    ((hk 2).fun_mul ((hprod.fun_mul (show Continuous (fun p : ℝ => ((v * p : ℝ) : ℂ) ^ 2)
      by fun_prop)).mul_const factor))).intervalIntegrable (μ := volume) 0 pMax
  have _hleft := _hkernel₂.const_mul measure
  have _hright := _hi.const_mul (2 * measure * (v : ℂ) ^ 2 * factor)
  have hdiag :=
    (finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient_diagonal_ra_denominator_harmonics
      v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax).2
  dsimp only at hdiag
  refine hdiag.trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [gaussianCrossed_radialRAProduct_eq_realLorentzian
    v m probeEnergy broadening disorderStrength hbar pMax p hbroadening]
  generalize (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ)⁻¹ = c
  push_cast
  ring

/-- The **actual Dyson K2 off-shell spectral contribution vanishes in the
zero-width limit** on any fixed radial interval uniformly separated from
the moving Dyson shell. This is a genuine asymptotic statement: the
Lorentzian width and center may both depend on arbitrary regulators,
including the ordered broadening/disorder trajectory. Only their
explicitly stated width convergence and spectral separation are used. -/
theorem tendsto_finiteCutoffContinuumBornDysonGaussianCrossedK2_offShell_width_integral_zero
    {ι : Type*} {l : Filter ι}
    (v m probeEnergy hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius a b δ : ℝ)
    (broadening disorderStrength : ι → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pMax)
    (hδ : 0 < δ)
    (hwidth : Tendsto
      (fun t =>
        (finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
          hbar pMax).im)
      l (nhds 0))
    (hsep : ∀ᶠ t in l, ∀ p ∈ Set.Icc a b,
      δ ≤ |(finiteCutoffContinuumBornDysonDenominator
        .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
        hbar pMax).re - v ^ 2 * p ^ 2|) :
    Tendsto
      (fun t =>
        let D0 := finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
          hbar pMax
        (D0.im : ℂ) *
          ∫ p in a..b,
            (p : ℂ) ^ 3 *
              polarFourierAngularKernel 2 (p * radius / hbar) *
              (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ)⁻¹)
      l (nhds 0) := by
  let D0 : ι → ℂ := fun t =>
    finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
      hbar pMax
  have hne (t : ι) (ht : ∀ p ∈ Set.Icc a b, δ ≤ |(D0 t).re - v ^ 2 * p ^ 2|)
      (p : ℝ) (hp : p ∈ Set.Icc a b) :=
    gaussianCrossed_K2_offShell_ne_zero v a b δ (D0 t) hδ ht p hp
  have _hi (t : ι) (ht : ∀ p ∈ Set.Icc a b, δ ≤ |(D0 t).re - v ^ 2 * p ^ 2|) :=
    intervalIntegrable_gaussianCrossed_K2 v radius hbar a b (D0 t) hab (hne t ht)
  exact Lorentzian.tendsto_width_mul_integral_offShell_zero
    (fun _ p => (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar))
    (fun t p => (D0 t).re - v ^ 2 * p ^ 2) (fun t => (D0 t).im)
    a b δ (pMax ^ 3 * (2 * Real.pi)) hab hδ hwidth
    (Filter.Eventually.of_forall fun _ =>
      ((Complex.continuous_ofReal.pow 3).mul ((continuous_polarFourierAngularKernel 2).comp
        ((continuous_id.mul continuous_const).div_const hbar))).intervalIntegrable a b)
    (Filter.Eventually.of_forall fun _ => by fun_prop)
    (Filter.Eventually.of_forall fun _ p hp => by
      have hp0 : 0 ≤ p := ha.trans hp.1
      have hpUpper : p ≤ pMax := hp.2.trans hb
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
      exact mul_le_mul (pow_le_pow_left₀ hp0 hpUpper 3)
        ((polarFourierAngularKernel_norm_le 2) _) (norm_nonneg _)
        (pow_nonneg (hp0.trans hpUpper) 3)) hsep


/-- The off-shell part of the *dressed physical K2 crossed current* has
zero width-normalized limit whenever the actual ladder factor approaches
a finite value. This keeps the original Fourier measure and v² factor.
The needed finite-ladder limit is stated explicitly rather than silently
inferred from the spectral width limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonGaussianCrossedK2_offShell_dressedCurrent_zero
    {ι : Type*} {l : Filter ι}
    (v m probeEnergy hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius a b δ : ℝ)
    (broadening disorderStrength : ι → ℝ) (factorLimit : ℂ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pMax)
    (hδ : 0 < δ)
    (hwidth : Tendsto
      (fun t =>
        (finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
          hbar pMax).im)
      l (nhds 0))
    (hsep : ∀ᶠ t in l, ∀ p ∈ Set.Icc a b,
      δ ≤ |(finiteCutoffContinuumBornDysonDenominator
        .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
        hbar pMax).re - v ^ 2 * p ^ 2|)
    (hfactor : Tendsto
      (fun t => finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
        v m probeEnergy (broadening t) (disorderStrength t) hbar pMax)
      l (nhds factorLimit)) :
    Tendsto
      (fun t =>
        let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
          v m probeEnergy (broadening t) (disorderStrength t) hbar pMax
        let D0 := finiteCutoffContinuumBornDysonDenominator
          .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
          hbar pMax
        ((D0.im : ℂ) *
            (2 * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) * (v : ℂ) ^ 2 * factor)) *
          ∫ p in a..b,
            (p : ℂ) ^ 3 *
              polarFourierAngularKernel 2 (p * radius / hbar) *
              (((D0.re - v ^ 2 * p ^ 2) ^ 2 + D0.im ^ 2 : ℝ) : ℂ)⁻¹)
      l (nhds 0) := by
  let D0 : ι → ℂ := fun t =>
    finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy (broadening t) (disorderStrength t)
      hbar pMax
  have hne (t : ι) (ht : ∀ p ∈ Set.Icc a b, δ ≤ |(D0 t).re - v ^ 2 * p ^ 2|)
      (p : ℝ) (hp : p ∈ Set.Icc a b) :=
    gaussianCrossed_K2_offShell_ne_zero v a b δ (D0 t) hδ ht p hp
  have _hi (t : ι) (ht : ∀ p ∈ Set.Icc a b, δ ≤ |(D0 t).re - v ^ 2 * p ^ 2|) :=
    intervalIntegrable_gaussianCrossed_K2 v radius hbar a b (D0 t) hab (hne t ht)
  let dressed : ι → ℂ := fun t =>
    (2 * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) * (v : ℂ) ^ 2) *
      finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
        v m probeEnergy (broadening t) (disorderStrength t) hbar pMax
  have htail :=
    tendsto_finiteCutoffContinuumBornDysonGaussianCrossedK2_offShell_width_integral_zero
      v m probeEnergy hbar pMax radius a b δ broadening disorderStrength
      ha hab hb hδ hwidth hsep
  have hdressed : Tendsto dressed l
      (nhds ((2 * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        (v : ℂ) ^ 2) * factorLimit)) :=
    tendsto_const_nhds.mul hfactor
  have h := hdressed.mul htail
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hsep] with t ht
  dsimp only [dressed]
  ring


/-- The **actual finite-cutoff dressed crossed K2 current**, multiplied by
the actual Dyson width, is *exactly* a spectral Lorentzian convolution
on the physical energy shell. It is this integral, not an independently
declared reference kernel, whose eventual on-shell limit must be proved.

No clean-spectrum replacement or order interchange is made. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedInPlaneK2_width_eq_energyShell
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar]
    (pMax radius : ℝ)
    (hv : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hwidth : (finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax).im ≠ 0) :
    let D0 := finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
    let factor := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m probeEnergy broadening disorderStrength hbar pMax
    let measure := (((momentumMeasurePrefactor hbar : ℝ) : ℂ))
    let jxx := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .x 0 v m probeEnergy broadening disorderStrength hbar pMax radius
    let jyy := finiteCutoffContinuumBornDysonGaussianCrossedRadialCurrentPauliCoefficient
      .y 1 v m probeEnergy broadening disorderStrength hbar pMax radius
    (((2 * v ^ 4 : ℝ) : ℂ)) * (D0.im : ℂ) * (jxx - jyy) =
      (2 * measure * (v : ℂ) ^ 2 * factor) *
        ∫ offset in -D0.re..(v ^ 2 * pMax ^ 2 - D0.re),
          (Lorentzian.spectralKernel offset D0.im : ℂ) *
            ((D0.re + offset : ℝ) : ℂ) *
            (polarFourierAngularKernel 2)
              (Real.sqrt (max 0 ((D0.re + offset) / v ^ 2)) * radius / hbar) := by
  dsimp only
  let D0 := finiteCutoffContinuumBornDysonDenominator
    .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax
  have _hi : IntervalIntegrable (fun offset : ℝ =>
      (Lorentzian.spectralKernel offset D0.im : ℂ) * ((D0.re + offset : ℝ) : ℂ) *
        polarFourierAngularKernel 2 (Real.sqrt (max 0 ((D0.re + offset) / v ^ 2)) * radius / hbar))
      volume (-D0.re) (v ^ 2 * pMax ^ 2 - D0.re) := by
    apply Continuous.intervalIntegrable
    exact ((Complex.continuous_ofReal.comp
      (Lorentzian.continuous_spectralKernel_fixed_broadening D0.im hwidth)).mul
      (by fun_prop)).mul ((continuous_polarFourierAngularKernel 2).comp (by fun_prop))
  have hj := finiteCutoffContinuumBornDysonGaussianCrossedInPlaneK2_eq_realLorentzian
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  have hsub := Lorentzian.integral_radialCubic_mul_spectralKernel v D0.re D0.im pMax
    (fun p => polarFourierAngularKernel 2 (p * radius / hbar))
    ((continuous_polarFourierAngularKernel 2).comp (by fun_prop)) hv hpMax hwidth
  dsimp only at hj hsub
  rw [hj, ← hsub]
  ring

/-- A fixed positive offset window eventually lies strictly inside the
actual moving Born-Dyson spectral interval after the external broadening
boundary, for sufficiently weak positive disorder.

The clean squared-energy coordinate is E0 = ε²−m². This is the endpoint control
needed to split the physical finite-cutoff energy-shell integral into a
centered window and two off-shell tails. -/
theorem eventually_finiteCutoffContinuumBornDysonGaussianCrossedK2_cleanWindow_in_boundaryShell
    (v m probeEnergy hbar pMax windowRadius : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hwindowLower : windowRadius < probeEnergy ^ 2 - m ^ 2)
    (hwindowUpper :
      windowRadius < v ^ 2 * pMax ^ 2 - (probeEnergy ^ 2 - m ^ 2)) :
    ∀ᶠ W : ℝ in nhdsWithin 0 (Set.Ioi 0),
      -(finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        .retarded v m 0 probeEnergy W hbar pMax).re < -windowRadius ∧
      windowRadius < v ^ 2 * pMax ^ 2 -
        (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
          .retarded v m 0 probeEnergy W hbar pMax).re := by
  letI : NeZero v := ⟨hvelocity⟩
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let A : ℝ → ℝ := fun W =>
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .retarded v m 0 probeEnergy W hbar pMax).re
  have hcenter : Tendsto A l (nhds (probeEnergy ^ 2 - m ^ 2)) :=
    (tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff).1
  have hright : probeEnergy ^ 2 - m ^ 2 <
      v ^ 2 * pMax ^ 2 - windowRadius := by linarith
  have hinside := hcenter.eventually (Ioo_mem_nhds hwindowLower hright)
  filter_upwards [hinside] with W hW
  have hA : windowRadius < A W ∧ A W < v ^ 2 * pMax ^ 2 - windowRadius := by
    simpa only [Set.mem_Ioo] using hW
  dsimp only [A] at hA
  constructor <;> linarith

/-- The actual positive Born-Dyson width, along the physical
zero-external-broadening then weak-disorder trajectory, concentrates
the nonconstant second Fourier harmonic in a fixed centered window.

The radial weight uses the positive part of the squared momentum outside the shell.
The Bessel weight is evaluated at the clean shell E0=ε²−m² in this
theorem; the distinct moving-center correction and asymmetric tails
still need to be controlled for the full crossed-current limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonGaussianCrossedK2_cleanCenteredWindow
    (v m probeEnergy hbar pMax radius windowRadius : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hwindowPos : 0 < windowRadius) :
    let E0 := probeEnergy ^ 2 - m ^ 2
    let width := fun W : ℝ =>
      (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        .retarded v m 0 probeEnergy W hbar pMax).im
    Tendsto
      (fun W : ℝ =>
        ∫ offset in -windowRadius..windowRadius,
          (Lorentzian.spectralKernel offset (width W) : ℂ) *
            ((E0 + offset : ℝ) : ℂ) *
            (polarFourierAngularKernel 2)
              (Real.sqrt (max 0 ((E0 + offset) / v ^ 2)) * radius / hbar))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi •
        ((E0 : ℂ) *
          (polarFourierAngularKernel 2)
            (Real.sqrt ((probeEnergy ^ 2 - m ^ 2) / v ^ 2) * radius / hbar)))) := by
  letI : NeZero v := ⟨hvelocity⟩
  dsimp only
  let E0 : ℝ := probeEnergy ^ 2 - m ^ 2
  let width : ℝ → ℝ := fun W =>
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .retarded v m 0 probeEnergy W hbar pMax).im
  have _hi (W : ℝ) : IntervalIntegrable (fun offset : ℝ =>
      (Lorentzian.spectralKernel offset (width W) : ℂ) * ((E0 + offset : ℝ) : ℂ) *
        polarFourierAngularKernel 2 (Real.sqrt (max 0 ((E0 + offset) / v ^ 2)) * radius / hbar))
      volume (-windowRadius) windowRadius := by
    by_cases hwidth : width W = 0
    · simp [Lorentzian.spectralKernel, hwidth]
    apply Continuous.intervalIntegrable
    exact ((Complex.continuous_ofReal.comp
      (Lorentzian.continuous_spectralKernel_fixed_broadening (width W) hwidth)).mul
      (by fun_prop)).mul ((continuous_polarFourierAngularKernel 2).comp (by fun_prop))
  let factor : ℝ × ℝ → ℂ := fun q =>
    ((E0 + q.1 : ℝ) : ℂ) *
      (polarFourierAngularKernel 2)
        (Real.sqrt (max 0 ((E0 + q.1) / v ^ 2)) * radius / hbar)
  have hfactor : Continuous factor :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).mul
      ((continuous_polarFourierAngularKernel 2).comp (by fun_prop))
  have hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧ ContinuousOn factor
      (Set.Icc (-windowRadius) windowRadius ×ˢ Set.Icc (0 : ℝ) etaMax) :=
    ⟨1, by norm_num, hfactor.continuousOn⟩
  have _hint (η : ℝ) : IntervalIntegrable (fun x =>
      (Lorentzian.spectralKernel x η : ℂ) * factor (x, η)) volume (-windowRadius) windowRadius := by
    by_cases hη : η = 0
    · simp [Lorentzian.spectralKernel, hη]
    exact ((Complex.continuous_ofReal.comp
      (Lorentzian.continuous_spectralKernel_fixed_broadening η hη)).mul
      (hfactor.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hPole := Lorentzian.tendsto_integral_spectralKernel_mul
    factor windowRadius hwindowPos hrectangle
  have hWidth : Tendsto width
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    (tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff).2.1
  have hResult := hPole.comp hWidth
  have hpos : 0 ≤ E0 / v ^ 2 := by
    apply div_nonneg _ (sq_pos_of_ne_zero hvelocity).le
    unfold E0
    rw [← sq_abs m]
    nlinarith [abs_nonneg m]
  simpa only [factor, width, add_zero, max_eq_right hpos, Function.comp_def, mul_assoc] using hResult


/-- The **physical moving-center K2 regular factor** converges
*uniformly on every fixed squared-energy-offset window* to the clean-shell
regular factor when the external regulator has first been removed.

The actual spectral center is the real part of the retarded
Born-Dyson zero-broadening boundary; its convergence is furnished by
the physical Dyson-shell theorem. Uniformity (not merely pointwise
convergence) is needed before inserting the difference under the
singular Lorentzian kernel. Below the band edge we take the positive part of
the squared momentum, extending the radial argument by zero. -/
theorem tendstoUniformlyOn_finiteCutoffContinuumBornDysonGaussianCrossedK2_movingCenterFactor
    (v m probeEnergy hbar pMax radius windowRadius : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    let E0 := probeEnergy ^ 2 - m ^ 2
    let center := fun W : ℝ =>
      (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
        .retarded v m 0 probeEnergy W hbar pMax).re
    TendstoUniformlyOn
      (fun W offset =>
        ((center W + offset : ℝ) : ℂ) *
          (polarFourierAngularKernel 2)
            (Real.sqrt (max 0 ((center W + offset) / v ^ 2)) * radius / hbar))
      (fun offset =>
        ((E0 + offset : ℝ) : ℂ) *
          (polarFourierAngularKernel 2)
            (Real.sqrt (max 0 ((E0 + offset) / v ^ 2)) * radius / hbar))
      (nhdsWithin 0 (Set.Ioi 0))
      (Set.Icc (-windowRadius) windowRadius) := by
  letI : NeZero v := ⟨hvelocity⟩
  dsimp only
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let E0 : ℝ := probeEnergy ^ 2 - m ^ 2
  let center : ℝ → ℝ := fun W =>
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      .retarded v m 0 probeEnergy W hbar pMax).re
  let F : ℝ → ℝ → ℂ := fun a offset =>
    ((a + offset : ℝ) : ℂ) *
      (polarFourierAngularKernel 2)
        (Real.sqrt (max 0 ((a + offset) / v ^ 2)) * radius / hbar)
  let U : Set ℝ := Set.Icc (E0 - 1) (E0 + 1)
  let V : Set ℝ := Set.Icc (-windowRadius) windowRadius
  have hcont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) :=
    (Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).mul
      ((continuous_polarFourierAngularKernel 2).comp (by fun_prop))
  have hU : IsCompact U := isCompact_Icc
  have hV : IsCompact V := isCompact_Icc
  have huniformContinuous : UniformContinuousOn (Function.uncurry F) (U ×ˢ V) :=
    IsCompact.uniformContinuousOn_of_continuous
      (s := U ×ˢ V) (f := Function.uncurry F) (hU.prod hV) hcont.continuousOn
  have hE0 : E0 ∈ U := by
    dsimp [U]
    constructor <;> linarith
  have hUniform : TendstoUniformlyOn F (F E0) (nhdsWithin E0 U) V :=
    huniformContinuous.tendstoUniformlyOn hE0
  have hCenter : Tendsto center l (nhds E0) :=
    (tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
      v m probeEnergy hbar pMax hvelocity hhbar hmetal hcutoff).1
  have hCenterWithin : Tendsto center l (nhdsWithin E0 U) :=
    tendsto_nhdsWithin_iff.mpr ⟨hCenter,
      (hCenter.eventually (Ioo_mem_nhds
        (by linarith : E0 - 1 < E0) (by linarith : E0 < E0 + 1))).mono
          (fun _ hW => ⟨hW.1.le, hW.2.le⟩)⟩
  change TendstoUniformlyOn (fun W offset => F (center W) offset) (F E0) l V
  intro entourage hEntourage
  exact hCenterWithin (hUniform entourage hEntourage)

open scoped Matrix.Norms.Operator

private theorem orientation_numerator_bound {B : Type*} [NormedRing B]
    (L A V S : B) (P : ℝ) (hS : ‖S‖ ≤ P) :
    ‖(L + S) * V * (A + S) - (A + S) * V * (L + S)‖ ≤
      2 * ‖L - A‖ * ‖V‖ * (‖A‖ + P) := by
  have hd : (L + S) * V * (A + S) - (A + S) * V * (L + S) =
      (L - A) * V * (A + S) - (A + S) * V * (L - A) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
  have ha : ‖A + S‖ ≤ ‖A‖ + P := (norm_add_le _ _).trans (add_le_add_right hS _)
  have h3 (X Y Z : B) : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [hd]
  calc
    _ ≤ ‖(L - A) * V * (A + S)‖ + ‖(A + S) * V * (L - A)‖ := norm_sub_le _ _
    _ ≤ ‖L - A‖ * ‖V‖ * ‖A + S‖ + ‖A + S‖ * ‖V‖ * ‖L - A‖ :=
      add_le_add (h3 _ _ _) (h3 _ _ _)
    _ = (2 * ‖L - A‖ * ‖V‖) * ‖A + S‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem norm_weightedFourier_le_shellMass
    (v m E η W hbar P C : ℝ) [NeZero hbar] (r : Fin 2 → ℝ) (f : ℝ → ℝ → ℂ)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hfcont : Continuous (Function.uncurry f))
    (hf : ∀ p ∈ Set.Icc 0 P, ∀ θ : ℝ, ‖f p θ‖ ≤ C /
      Complex.normSq (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P)) :
    ‖(W : ℂ) * finiteCutoffMomentumPolarInverseFourier hbar P f r‖ ≤
      C * finiteCutoffBornDysonWeightedShellMass v m E η W hbar P := by
  let D p := finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P
  have _hD (p : ℝ) : Complex.normSq (D p) ≠ 0 :=
    (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E η W hbar P hη hW hP)).ne'
  let k p := p / Complex.normSq (D p)
  have hd : Continuous D := by unfold D finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator; fun_prop
  have hc : Continuous k := continuous_id.div (Complex.continuous_normSq.comp hd) _hD
  have he : (fun p => p * (C / Complex.normSq (D p))) = (fun p => C * k p) := by
    funext p
    dsimp [k]
    ring
  have hi : IntervalIntegrable (fun p => p * (C / Complex.normSq (D p))) volume 0 P := by
    rw [he]
    exact (hc.const_mul C).intervalIntegrable _ _
  have hr := norm_finiteCutoffMomentumPolarInverseFourier_le_radialIntegral
    hbar P f (fun p => C / Complex.normSq (D p)) r hP hfcont hi hf
  rw [he, intervalIntegral.integral_const_mul] at hr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
  apply (mul_le_mul_of_nonneg_left hr hW).trans_eq
  simp only [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hη, ite_eq_left hW, ite_eq_left hP,
    weightedMomentumMeasurePrefactor, fullAngleMomentumMeasurePrefactor, k, D]
  ring

/-- Momentum-independent matrix in the numerator of the actual Dirac Born-Dyson propagator. -/
def finiteCutoffBornDysonZeroMomentumNumerator (s : SpectralSide) (v m E η W hbar P : ℝ) [NeZero hbar] : InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornEffectiveEnergy s v m E η W hbar P • (1 : InternalSpace.PauliMatrix) +
    finiteCutoffContinuumBornEffectiveMass s v m E η W hbar P • InternalSpace.pauliZ

private def momentumSpinorPart (v p θ : ℝ) : InternalSpace.PauliMatrix :=
  ((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY

private theorem greenMatrix_eq_split_numerator (s : SpectralSide) (v m E η W hbar P p θ : ℝ) [NeZero hbar]
    (_hd : finiteCutoffContinuumBornDysonDenominator s v m p 0 E η W hbar P ≠ 0) :
    finiteCutoffContinuumBornDysonGreenMatrix s v m (p * Real.cos θ) (p * Real.sin θ) E η W hbar P =
      (finiteCutoffContinuumBornDysonDenominator s v m p 0 E η W hbar P)⁻¹ •
        (finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P + momentumSpinorPart v p θ) := by
  rw [finiteCutoffContinuumBornDysonGreenMatrix_polar_eq]
  simp only [InternalSpace.polarPauliMatrix, finiteCutoffBornDysonZeroMomentumNumerator, momentumSpinorPart,
    finiteCutoffContinuumBornDysonScalarCoefficient, finiteCutoffContinuumBornDysonPauliCoefficient,
    diracGreenReciprocal_of_ne_zero _hd, InternalSpace.pauliAxisComponent, smul_add, smul_smul, Complex.ofReal_mul]
  module

private theorem momentumSpinorPart_norm_le (v p θ P : ℝ) (hp : p ∈ Set.Icc 0 P) :
    ‖momentumSpinorPart v p θ‖ ≤ |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖) := by
  have h0 := abs_nonneg v
  have hp0 := hp.1
  have hb (x : ℝ) (hx : |x| ≤ 1) : |v * p * x| ≤ |v| * P := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    exact (mul_le_mul_of_nonneg_left hx (mul_nonneg h0 hp0)).trans
      (by simpa using mul_le_mul_of_nonneg_left hp.2 h0)
  unfold momentumSpinorPart
  apply (norm_add_le _ _).trans
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_add]
  gcongr
  · exact hb _ (Real.abs_cos_le_one _)
  · exact hb _ (Real.abs_sin_le_one _)

private theorem norm_greenEntry_le_retarded_shell
    (s : SpectralSide) (v m E η W hbar P p θ : ℝ) [NeZero hbar] (i j : Fin 2) (hη : η ≠ 0)
    (hW : 0 ≤ W) (hP : 0 ≤ P) (hp : p ∈ Set.Icc 0 P) :
    ‖finiteCutoffContinuumBornDysonGreenMatrix s v m (p * Real.cos θ) (p * Real.sin θ)
      E η W hbar P i j‖ ≤
      (‖finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P‖ +
        |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)) /
      ‖finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P‖ := by
  have _hne := finiteCutoffContinuumBornDysonDenominator_ne_zero .retarded v m p 0 E η W hbar P hη hW hP
  let D := fun side => finiteCutoffContinuumBornDysonDenominator side v m p 0 E η W hbar P
  have hd : ‖D s‖ = ‖D .retarded‖ := by
    cases s with
    | retarded => rfl
    | advanced =>
      have h : star (D .retarded) = D .advanced :=
        star_finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P hη
      rw [← h, norm_star]
  let G := finiteCutoffContinuumBornDysonGreenMatrix s v m (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
  let N := finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P
  change ‖G i j‖ ≤ (‖N‖ + _) / ‖D .retarded‖
  apply (Matrix.norm_apply_le_linfty_opNorm G i j).trans
  have hds : D s ≠ 0 := finiteCutoffContinuumBornDysonDenominator_ne_zero
    s v m p 0 E η W hbar P hη hW hP
  have hG : G = (D s)⁻¹ • (N + momentumSpinorPart v p θ) :=
    greenMatrix_eq_split_numerator s v m E η W hbar P p θ hds
  rw [hG, norm_smul, norm_inv, hd, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add le_rfl (momentumSpinorPart_norm_le v p θ P hp)))
    (inv_nonneg.mpr (norm_nonneg _))


/-- The squared norm of each regulated Dirac Green entry is integrable over the entire
displacement plane. Its mass is exactly the momentum-disk mass with the physical measure. -/
theorem finiteCutoffBornDyson_realSpaceGreen_plancherel
    (s : SpectralSide) (v m E η W hbar P : ℝ) [NeZero hbar] (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hh : hbar ≠ 0) (hP : 0 ≤ P) :
    let G := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W hbar P
    Integrable (fun r => ‖G r i j‖ ^ 2) ∧
      (∫ r, ‖G r i j‖ ^ 2) = momentumMeasurePrefactor hbar *
        ∫ p in momentumDisk P, ‖finiteCutoffContinuumBornDysonGreenMatrix
          s v m (p 0) (p 1) E η W hbar P i j‖ ^ 2 := by
  let f (k : Fin 2 → ℝ) := finiteCutoffContinuumBornDysonGreenMatrix
    s v m (k 0) (k 1) E η W hbar P i j
  have hc : Continuous f :=
    (continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m E η W hbar P hη hW hP).matrix_elem i j
  have _hi := integrableOn_momentumDisk (hc.norm.pow 2) P
  let g := finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => f (polarPoint2D p θ))
  change Integrable (fun r => ‖g r‖ ^ 2) ∧ (∫ r, ‖g r‖ ^ 2) =
    momentumMeasurePrefactor hbar * ∫ k in momentumDisk P, ‖f k‖ ^ 2
  exact integral_norm_sq_finiteCutoffMomentumPolarInverseFourier hbar P hh hP f hc

/-- At finite regulators the full displacement mass of each physical Born–Dyson Green
entry is bounded by the actual weighted retarded shell mass. Neither compact support
in displacement nor a disorder-independent pointwise pole bound is used. -/
theorem disorder_mul_integral_norm_sq_realSpaceGreen_le_shellMass
    (s : SpectralSide) (v m E η W hbar P : ℝ) [NeZero hbar] (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hh : hbar ≠ 0) (hP : 0 ≤ P) :
    W * (∫ r, ‖finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W hbar P r i j‖ ^ 2) ≤
      (‖finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P‖ +
        |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)) ^ 2 * finiteCutoffBornDysonWeightedShellMass v m E η W hbar P := by
  have hplan := finiteCutoffBornDyson_realSpaceGreen_plancherel s v m E η W hbar P i j hη hW hh hP
  have _hiG := hplan.1
  let f (k : Fin 2 → ℝ) := finiteCutoffContinuumBornDysonGreenMatrix s v m (k 0) (k 1) E η W hbar P i j
  let C := ‖finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P‖ + |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  have hc : Continuous f := (continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m E η W hbar P hη hW hP).matrix_elem i j
  let ψ (k : Fin 2 → ℝ) : ℂ := ↑(‖f k‖^2)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp (hc.norm.pow 2)
  have hb := norm_weightedFourier_le_shellMass v m E η W hbar P (C^2) 0
    (fun p θ => ψ (polarPoint2D p θ)) hη hW hP
    (hψ.comp (continuous_polarPoint2D continuous_fst continuous_snd)) (by
      intro p hp θ
      have h := norm_greenEntry_le_retarded_shell s v m E η W hbar P p θ i j hη hW hP hp
      simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖f (polarPoint2D p θ)‖))]
      rw [Complex.normSq_eq_norm_sq, ← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2)
  have _hi := integrableOn_momentumDisk (hc.norm.pow 2) P
  have _hψ := integrableOn_momentumDisk hψ P
  have hz : finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => ψ (polarPoint2D p θ)) 0 =
      ((momentumMeasurePrefactor hbar * ∫ k in momentumDisk P, ‖f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← integral_complex_ofReal,
      finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ (fun p θ => ψ (polarPoint2D p θ)) _
        (hψ.comp (continuous_polarPoint2D continuous_fst continuous_snd))]
    simp only [dotProduct_zero, zero_div, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    congr 1
    exact (integral_momentumDisk_eq_polar P hP ψ hψ).symm
  rw [hz, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hW (mul_nonneg (momentumMeasurePrefactor_pos hbar hh).le
      (integral_nonneg fun _ => sq_nonneg _)))] at hb
  rw [hplan.2]
  exact hb

/-- In the metallic fixed-cutoff regime, the positive external width may tend to zero
first and then the positive disorder strength. The disorder-normalized full-plane
Green mass remains bounded, on either spectral side. -/
theorem isBoundedUnder_disorder_mul_integral_norm_sq_realSpaceGreen_ordered
    (v m E hbar P : ℝ) [NeZero hbar] (s : SpectralSide) (i j : Fin 2) (hv : v ≠ 0) (hh : hbar ≠ 0)
    (hP : 0 ≤ P) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    (l.curry l).IsBoundedUnder (· ≤ ·) fun q : ℝ × ℝ =>
      q.1 * ∫ r, ‖finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 hbar P r i j‖ ^ 2 := by
  letI : NeZero v := ⟨hv⟩
  intro l
  have _hiDisk (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    integrableOn_momentumDisk
      (((continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m E q.2 q.1 hbar P
        hη.ne' hW.le hP).matrix_elem i j).norm.pow 2) P
  have _hiG (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    (finiteCutoffBornDyson_realSpaceGreen_plancherel s v m E q.2 q.1 hbar P i j
      hη.ne' hW.le hh hP).1
  let C (q : ℝ × ℝ) := ‖finiteCutoffBornDysonZeroMomentumNumerator s v m E q.2 q.1 hbar P‖ +
    |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  obtain ⟨_, hN⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have hc : Tendsto C (l.curry l) (nhds _) :=
    ((((hN s).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((hN s).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ)))).norm.add_const _)
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hv hh hP hmetal hcut
  obtain ⟨K, hK⟩ := ((hc.pow 2).mul hm).isBoundedUnder_le
  refine ⟨K, ?_⟩
  change ∀ᶠ q : ℝ × ℝ in l.curry l,
    q.1 * (∫ r, ‖finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 hbar P r i j‖ ^ 2) ≤ K
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  exact ((eventually_map.mp hK).and hpos).mono fun q hq =>
    have _hireg := _hiG q hq.2.1 hq.2.2
    (disorder_mul_integral_norm_sq_realSpaceGreen_le_shellMass s v m E q.2 q.1 hbar P i j
      hq.2.2.ne' hq.2.1.le hh hP).trans hq.1

private theorem continuous_bornDyson_polar_entry (s : SpectralSide)
    (v m E η W hbar P : ℝ) [NeZero hbar] (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    Continuous (Function.uncurry fun p θ => finiteCutoffContinuumBornDysonGreenMatrix s v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P i j) := by
  have hc := (continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m E η W hbar P
    hη hW hP).matrix_elem i j
  change Continuous (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonGreenMatrix s v m
    (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) E η W hbar P i j)
  simpa only [Function.comp_def, polarPoint2D, Matrix.cons_val_zero, Matrix.cons_val_one] using
    hc.comp (continuous_polarPoint2D continuous_fst continuous_snd)

/-- At fixed metallic momentum cutoff, the disorder-square-root-normalized *single*
Born-Dyson propagator vanishes uniformly over all Fourier displacements, on either
spectral side. The external width tends to zero first. The proof uses the finite
weighted-pair shell bound and an auxiliary smoothed window, not a pointwise bound on
the zero-disorder propagator at its pole. -/
theorem tendstoUniformly_sqrtDisorder_fourierGreen_ordered
    (v m E hbar P : ℝ) [NeZero hbar] (s : SpectralSide) (i j : Fin 2) (hv : v ≠ 0) (hh : hbar ≠ 0)
    (hP : 0 ≤ P) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G := fun (q : ℝ × ℝ) p θ => finiteCutoffContinuumBornDysonGreenMatrix s v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 hbar P
    TendstoUniformly (fun q : ℝ × ℝ => fun r => ((√q.1 : ℝ) : ℂ) *
      finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => G q p θ i j) r)
      (fun _ => 0) (l.curry l) := by
  letI : NeZero v := ⟨hv⟩
  intro l G
  let z := fun q : ℝ × ℝ => (finiteCutoffContinuumBornEffectiveEnergy .retarded v m E q.2 q.1 hbar P) ^ 2 -
    (finiteCutoffContinuumBornEffectiveMass .retarded v m E q.2 q.1 hbar P) ^ 2
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := by
        simp [finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, D, z]
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l := Filter.tendsto_fst.mono_left Filter.curry_le_prod
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  have hne : ∀ᶠ q in l.curry l, ∀ p, D q p ≠ 0 := by
    filter_upwards [hpos] with q hq p
    rw [← heq]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero .retarded v m p 0 E q.2 q.1 hbar P hq.2.ne' hq.1.le hP
  let μ := fullAngleMomentumMeasurePrefactor hbar
  have hμ : 0 < μ := fullAngleMomentumMeasurePrefactor_pos hbar hh
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hv hh hP hmetal hcut
  have hmass (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) (hd : ∀ p, D q p ≠ 0) :
      (finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P) / μ =
      q.1 * ∫ p in (0 : ℝ)..P, p / Complex.normSq (D q p) := by
    have _hn (p : ℝ) := (Complex.normSq_pos.mpr (hd p)).ne'
    have hc : Continuous (D q) := by unfold D; fun_prop
    have _hi : IntervalIntegrable (fun p => p / Complex.normSq (D q p)) volume 0 P :=
      (continuous_id.div (Complex.continuous_normSq.comp hc) _hn).intervalIntegrable 0 P
    have _hiD : IntervalIntegrable (fun p => p / Complex.normSq
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)) volume 0 P := by
      simp_rw [heq]
      exact _hi
    have _hd (p : ℝ) : Complex.normSq (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 E q.2 q.1 hbar P) ≠ 0 := by rw [heq]; exact _hn p
    rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hq.2.ne', ite_eq_left hq.1.le, ite_eq_left hP]
    unfold weightedMomentumMeasurePrefactor
    simp_rw [heq]
    apply (div_eq_iff hμ.ne').mpr
    dsimp [μ, fullAngleMomentumMeasurePrefactor]
    ring
  have hM := ((hm.div_const μ).congr' ((hpos.and hne).mono fun q hq =>
    hmass q hq.1 hq.2)).isBoundedUnder_le
  have _hiSingle (q : ℝ × ℝ) (hd : ∀ p : ℝ, D q p ≠ 0) :
      IntervalIntegrable (fun p => p / ‖z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖) volume 0 P := by
    have hc : Continuous (D q) := by unfold D; fun_prop
    exact (continuous_id.div hc.norm (fun p => norm_ne_zero_iff.mpr (hd p))).intervalIntegrable _ _
  have hsmall := Lorentzian.tendsto_sqrt_mul_radialSingleResolvent_of_bounded_shell v P _ z hv hP hw hne hM
  let N (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator s v m E q.2 q.1 hbar P
  let C (q : ℝ × ℝ) := ‖N q‖ + |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  obtain ⟨_, hN⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have hc : Tendsto C (l.curry l) (nhds _) :=
    ((((hN s).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((hN s).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ)))).norm.add_const _)
  have hb0 := (hc.const_mul μ).mul hsmall
  simp only [mul_zero] at hb0
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  refine (hb0.eventually (Iio_mem_nhds hε)).mp ?_
  refine (hpos.and hne).mono ?_
  intro q hdata
  have hq := hdata.1
  have hn := hdata.2
  intro heps r
  rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hd : Continuous (D q) := by unfold D; fun_prop
  have henv (p : ℝ) (hp : p ∈ Set.Icc 0 P) (θ : ℝ) : ‖G q p θ i j‖ ≤ C q / ‖D q p‖ := by
    have _hden : ‖finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 E q.2 q.1 hbar P‖ ≠ 0 := by
      rw [heq]
      exact norm_ne_zero_iff.mpr (hn p)
    rw [← heq]
    exact norm_greenEntry_le_retarded_shell s v m E q.2 q.1 hbar P p θ i j hq.2.ne' hq.1.le hP hp
  have hint : IntervalIntegrable (fun p => p * (C q / ‖D q p‖)) volume 0 P :=
    (continuous_id.mul (continuous_const.div hd.norm (fun p => norm_ne_zero_iff.mpr (hn p)))).intervalIntegrable _ _
  have hf := norm_finiteCutoffMomentumPolarInverseFourier_le_radialIntegral hbar P
    (fun p θ => G q p θ i j) (fun p => C q / ‖D q p‖) r hP
    (continuous_bornDyson_polar_entry s v m E q.2 q.1 hbar P i j hq.2.ne' hq.1.le hP)
    hint henv
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _))
  apply lt_of_eq_of_lt _ heps
  change √q.1 * (μ * ∫ p in (0 : ℝ)..P, p * (C q / ‖D q p‖)) =
    (μ * C q) * (√q.1 * ∫ p in (0 : ℝ)..P, p / ‖D q p‖)
  simp_rw [show ∀ p : ℝ, p * (C q / ‖D q p‖) = C q * (p / ‖D q p‖) from fun p => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem green_current_eq_normSq_inv_smul
    (v m E η W hbar P p θ : ℝ) [NeZero hbar] (s : SpectralSide) (V : InternalSpace.PauliMatrix) (hη : η ≠ 0)
    (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let G := fun t => finiteCutoffContinuumBornDysonGreenMatrix t v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
    let N := fun t => finiteCutoffBornDysonZeroMomentumNumerator t v m E η W hbar P
    let D := fun t => finiteCutoffContinuumBornDysonDenominator t v m p 0 E η W hbar P
    let S := momentumSpinorPart v p θ
    G s * V * G s.opposite =
      ((Complex.normSq (D .retarded) : ℂ))⁻¹ • ((N s + S) * V * (N s.opposite + S)) := by
  intro G N D S
  have hd (t : SpectralSide) : D t ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero t v m p 0 E η W hbar P hη hW hP
  have _hn : (Complex.normSq (D .retarded) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hd .retarded)).ne'
  have hstar : star (D .retarded) = D .advanced :=
    star_finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W hbar P hη
  have hw : (D .retarded)⁻¹ * (D .advanced)⁻¹ = ((Complex.normSq (D .retarded) : ℂ))⁻¹ := by
    rw [← hstar, ← mul_inv]
    exact congrArg Inv.inv (Complex.mul_conj _)
  have hs : (D s.opposite)⁻¹ * (D s)⁻¹ = ((Complex.normSq (D .retarded) : ℂ))⁻¹ := by
    cases s with
    | retarded => exact (mul_comm _ _).trans hw
    | advanced => exact hw
  dsimp only [G]
  rw [greenMatrix_eq_split_numerator s v m E η W hbar P p θ (hd s),
    greenMatrix_eq_split_numerator s.opposite v m E η W hbar P p θ (hd s.opposite)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  change ((D s.opposite)⁻¹ * (D s)⁻¹) • ((N s + S) * V * (N s.opposite + S)) = _
  rw [hs]

/-- The finite-width, disorder-weighted Fourier transform of the actual orientation
difference, with any supplied constant vertex. Its absolute bound holds at **every**
separation, not just at `r=0`: the varying Fourier phase has unit modulus.
There is one scalar-disorder line in the normalization and no extra angular factor.
The bound uses the total radial shell mass fixed by the physical longitudinal rung. -/
theorem norm_weightedFourier_orientation_le_shellMass
    (v m E η W hbar P : ℝ) [NeZero hbar] (V : InternalSpace.PauliMatrix) (r : Fin 2 → ℝ) (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let G := fun s p θ => finiteCutoffContinuumBornDysonGreenMatrix s v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
    let A := finiteCutoffBornDysonZeroMomentumNumerator .advanced v m E η W hbar P
    let R := finiteCutoffBornDysonZeroMomentumNumerator .retarded v m E η W hbar P
    ‖(W : ℂ) * finiteCutoffMomentumPolarInverseFourier hbar P
      (fun p θ => ((G .retarded p θ * V * G .advanced p θ) -
        (G .advanced p θ * V * G .retarded p θ)) i j) r‖ ≤
      (2 * ‖R - A‖ * ‖V‖ * (‖A‖ + |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖))) *
        finiteCutoffBornDysonWeightedShellMass v m E η W hbar P := by
  intro G A R
  apply norm_weightedFourier_le_shellMass _ _ _ _ _ _ _ _ _ _ hη hW hP
  · have hc (s t : SpectralSide) :=
      continuous_bornDyson_polar_sandwich s t V v m E η W hbar P i j hη hW hP
    exact (hc .retarded .advanced).sub (hc .advanced .retarded)
  intro p hp θ
  let S := momentumSpinorPart v p θ
  let D := fun s => finiteCutoffContinuumBornDysonDenominator s v m p 0 E η W hbar P
  have _hn : (Complex.normSq (D .retarded) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E η W hbar P hη hW hP)).ne'
  have hs (s : SpectralSide) :=
    green_current_eq_normSq_inv_smul v m E η W hbar P p θ s V hη hW hP
  rw [show G .retarded p θ * V * G .advanced p θ = _ from hs .retarded,
    show G .advanced p θ * V * G .retarded p θ = _ from hs .advanced, ← smul_sub]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((Matrix.norm_apply_le_linfty_opNorm _ i j).trans
      (orientation_numerator_bound R A V S _ (momentumSpinorPart_norm_le v p θ P hp)))
    (inv_nonneg.mpr (Complex.normSq_nonneg _))

private theorem signedFourier_current_eq_sub (v m E η W hbar P : ℝ) [NeZero hbar]
    (V : InternalSpace.PauliMatrix) (r : Fin 2 → ℝ) (i j : Fin 2) (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let G := fun s p θ => finiteCutoffContinuumBornDysonGreenMatrix s v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
    let k := fun s t p θ => (G s p θ * V * G t p θ) i j
    finiteCutoffMomentumPolarInverseFourier hbar P (fun p θ => k .retarded .advanced p θ -
        k .advanced .retarded p θ) r =
      finiteCutoffMomentumPolarInverseFourier hbar P (k .retarded .advanced) r -
        finiteCutoffMomentumPolarInverseFourier hbar P (k .advanced .retarded) r := by
  intro G k
  have hc (s t : SpectralSide) : Continuous (Function.uncurry (k s t)) :=
    continuous_bornDyson_polar_sandwich s t V v m E η W hbar P i j hη hW hP
  exact finiteCutoffMomentumPolarInverseFourier_sub hbar P r _ _ (hc _ _) (hc _ _)

/-- The zero-momentum numerator jump is genuinely linear in disorder after taking the
external-width boundary at fixed positive disorder. The coefficient is independent of the
disorder, including the real Born shift; no diagonal path in the two parameters is used. -/
theorem tendsto_disorderInv_smul_zeroMomentumNumerator_jump
    (v m E hbar P : ℝ) [NeZero hbar] (hv : v ≠ 0) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let J := fun s => finiteCutoffContinuumBornDenominatorIntegralBoundaryValue s v m E P
    let d := ((fullAngleMomentumMeasurePrefactor hbar : ℝ) : ℂ) * (J .retarded - J .advanced)
    Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ)⁻¹ •
      (finiteCutoffBornDysonZeroMomentumNumerator .retarded v m E q.2 q.1 hbar P -
        finiteCutoffBornDysonZeroMomentumNumerator .advanced v m E q.2 q.1 hbar P))
      (l.curry l) (nhds ((-d * (E : ℂ)) • (1 : InternalSpace.PauliMatrix) + (d * (m : ℂ)) • InternalSpace.pauliZ)) := by
  intro l J d
  rw [tendsto_nhds]
  intro U hU hx
  change ∀ᶠ q : ℝ × ℝ in l.curry l, (q.1 : ℂ)⁻¹ •
    (finiteCutoffBornDysonZeroMomentumNumerator .retarded v m E q.2 q.1 hbar P -
      finiteCutoffBornDysonZeroMomentumNumerator .advanced v m E q.2 q.1 hbar P) ∈ U
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with W hW
  have hW' : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < W from hW))
  let B s := finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary s v m E W hbar P •
    (1 : InternalSpace.PauliMatrix) + finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary s v m E W hbar P • InternalSpace.pauliZ
  have hB (s : SpectralSide) :
      Tendsto (fun η => finiteCutoffBornDysonZeroMomentumNumerator s v m E η W hbar P) l (nhds (B s)) :=
    ((tendsto_finiteCutoffContinuumBornEffectiveEnergy_broadening_zero s v m E W hbar P hv hmetal hcut).smul
      (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((tendsto_finiteCutoffContinuumBornEffectiveMass_broadening_zero s v m E W hbar P hv hmetal hcut).smul
        (tendsto_const_nhds (x := InternalSpace.pauliZ)))
  have h := (tendsto_const_nhds (x := (W : ℂ)⁻¹)).smul ((hB .retarded).sub (hB .advanced))
  have eqB : (W : ℂ)⁻¹ • (B .retarded - B .advanced) =
      (-d * (E : ℂ)) • (1 : InternalSpace.PauliMatrix) + (d * (m : ℂ)) • InternalSpace.pauliZ := by
    dsimp only [B, finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary, d, J]
    rw [show ∀ a b c e : InternalSpace.PauliMatrix, a + b - (c + e) = (a - c) + (b - e) from by intros; abel]
    rw [← sub_smul, ← sub_smul, smul_add, smul_smul, smul_smul]
    push_cast
    congr 2 <;> field_simp <;> ring
  rw [eqB] at h
  exact h (hU.mem_nhds hx)

private theorem norm_scaled_current_entry
    (N : SpectralSide → InternalSpace.PauliMatrix) (s : SpectralSide) (V S : InternalSpace.PauliMatrix) (d c : ℝ)
    (i j : Fin 2) (hd : 0 < d) (hS : ‖S‖ ≤ c) :
    ‖(((d : ℂ)⁻¹ • ((N s + S) * V * (N s.opposite + S))) : InternalSpace.PauliMatrix) i j‖ ≤
      ((‖N .retarded‖ + c) * ‖V‖ * (‖N .advanced‖ + c)) / d := by
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  have hn (t : SpectralSide) : ‖N t + S‖ ≤ ‖N t‖ + c :=
    (norm_add_le (N t) S).trans (add_le_add (le_refl ‖N t‖) hS)
  have h : ‖(N s + S) * V * (N s.opposite + S)‖ ≤
      (‖N s‖ + c) * ‖V‖ * (‖N s.opposite‖ + c) := calc
    _ ≤ ‖N s + S‖ * ‖V‖ * ‖N s.opposite + S‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hn s) (norm_nonneg _)) (hn s.opposite)
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hn s)) (norm_nonneg _))
  apply (Matrix.norm_apply_le_linfty_opNorm _ i j).trans
  cases s with
  | retarded => exact h
  | advanced =>
    exact h.trans_eq (show (‖N .advanced‖ + c) * ‖V‖ * (‖N .retarded‖ + c) =
      (‖N .retarded‖ + c) * ‖V‖ * (‖N .advanced‖ + c) by ring)

/-- Below the positive metallic shell, the two-Green Fourier current is uniformly
bounded even *without* multiplying by disorder strength. This is uniform over all
displacements, matrix entries and both RA orientations. Only the Fourier integral
is restricted to the sub-shell disk; the propagators still use their full self-energy
cutoff `P`. Thus a disorder-weighted current from this disk is O(W) for bounded vertices. -/
theorem eventually_uniformly_bounded_subshell_fourier_current
    (v m E hbar P a : ℝ) [NeZero hbar] (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2)
    (haShell : v ^ 2 * a ^ 2 < E ^ 2 - m ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) s p θ := finiteCutoffContinuumBornDysonGreenMatrix s v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 hbar P
    ∃ C : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ (s : SpectralSide) (V : InternalSpace.PauliMatrix) r (i j : Fin 2),
      ‖finiteCutoffMomentumPolarInverseFourier hbar a
        (fun p θ => (G q s p θ * V * G q s.opposite p θ) i j) r‖ ≤ C * ‖V‖ := by
  letI : NeZero v := ⟨hv⟩
  intro l G
  let δ := (E ^ 2 - m ^ 2 - v ^ 2 * a ^ 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let N (s : SpectralSide) (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator s v m E q.2 q.1 hbar P
  let S₀ : InternalSpace.PauliMatrix := (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ
  let c := |v| * a * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  obtain ⟨_, he⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have hx (s : SpectralSide) : Tendsto (N s) (l.curry l) (nhds S₀) :=
    (((he s).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((he s).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ))))
  let z (q : ℝ × ℝ) := (finiteCutoffContinuumBornEffectiveEnergy .retarded v m E q.2 q.1 hbar P)^2 -
    (finiteCutoffContinuumBornEffectiveMass .retarded v m E q.2 q.1 hbar P)^2
  have hz : Tendsto (fun q => (z q).re) (l.curry l) (nhds (E ^ 2 - m ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp (((he .retarded).1.pow 2).sub ((he .retarded).2.pow 2))
    simpa only [Function.comp_def, z, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re] using h
  let B := fun q => (‖N .retarded q‖ + c) * (‖N .advanced q‖ + c)
  have hb : Tendsto B (l.curry l) (nhds _) := ((hx .retarded).norm.add_const c).mul ((hx .advanced).norm.add_const c)
  obtain ⟨b, hb⟩ := hb.isBoundedUnder_le
  have hsep : v^2 * a^2 + δ < E^2 - m^2 := by dsimp [δ]; linarith
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  refine ⟨fullAngleMomentumMeasurePrefactor hbar * (∫ p in (0 : ℝ)..a, p) * (b / δ^2), ?_⟩
  filter_upwards [hb, hz.eventually (Ioi_mem_nhds hsep), hpos] with q hB hq hpq
  intro s V r i j
  let K := (b / δ^2) * ‖V‖
  have hen (p : ℝ) (hp : p ∈ Set.Icc 0 a) (θ : ℝ) : ‖(G q s p θ * V * G q s.opposite p θ) i j‖ ≤ K := by
    let D := finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P
    have hDr : D.re = (z q).re - v^2 * p^2 := by
      dsimp [D, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, z]
      simp
    have hp2 : v^2 * p^2 ≤ v^2 * a^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1 hp.2 2) (sq_nonneg _)
    have hDr' : δ ≤ D.re := by rw [hDr]; change v^2 * a^2 + δ < (z q).re at hq; linarith
    have hd : δ^2 ≤ Complex.normSq D := by rw [Complex.normSq_apply]; nlinarith [sq_nonneg D.im, sq_le_sq' (by linarith : -D.re ≤ δ) hDr']
    have hdpos := (sq_pos_of_pos hδ).trans_le hd
    have hN := norm_scaled_current_entry (fun t => N t q) s V (momentumSpinorPart v p θ) (Complex.normSq D)
      c i j hdpos (momentumSpinorPart_norm_le v p θ a hp)
    rw [show G q s p θ * V * G q s.opposite p θ = _ from
      green_current_eq_normSq_inv_smul v m E q.2 q.1 hbar P p θ s V hpq.2.ne' hpq.1.le hP]
    refine hN.trans ?_
    calc
      _ = (B q / Complex.normSq D) * ‖V‖ := by dsimp only [B]; ring
      _ ≤ K := mul_le_mul_of_nonneg_right (div_le_div₀ (by
        exact (show 0 ≤ B q from by dsimp [B, c]; positivity).trans hB) hB (sq_pos_of_pos hδ) hd) (norm_nonneg _)
  have bound := norm_finiteCutoffMomentumPolarInverseFourier_le_radialIntegral hbar a
    (fun p θ => (G q s p θ * V * G q s.opposite p θ) i j) (fun _ => K) r ha
    (continuous_bornDyson_polar_sandwich s s.opposite V v m E q.2 q.1 hbar P i j hpq.2.ne' hpq.1.le hP)
    ((continuous_id.mul_const K).intervalIntegrable _ _) hen
  refine bound.trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  simp only [K, mul_assoc]

private theorem norm_weightedFourier_current_le_shellMass
    (v m E η W hbar P : ℝ) [NeZero hbar] (s : SpectralSide) (V : InternalSpace.PauliMatrix) (r : Fin 2 → ℝ) (i j : Fin 2)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let G := fun t p θ => finiteCutoffContinuumBornDysonGreenMatrix t v m
      (p * Real.cos θ) (p * Real.sin θ) E η W hbar P
    let N := fun t => finiteCutoffBornDysonZeroMomentumNumerator t v m E η W hbar P
    let c := |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
    ‖(W : ℂ) * finiteCutoffMomentumPolarInverseFourier hbar P
      (fun p θ => (G s p θ * V * G s.opposite p θ) i j) r‖ ≤
      ((‖N .retarded‖ + c) * ‖V‖ * (‖N .advanced‖ + c)) *
        finiteCutoffBornDysonWeightedShellMass v m E η W hbar P := by
  intro G N c
  apply norm_weightedFourier_le_shellMass _ _ _ _ _ _ _ _ _ _ hη hW hP
  · exact continuous_bornDyson_polar_sandwich s s.opposite V v m E η W hbar P i j hη hW hP
  intro p hp θ
  have hD := Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
    .retarded v m p 0 E η W hbar P hη hW hP)
  have _hn := Complex.ofReal_ne_zero.mpr hD.ne'
  rw [show G s p θ * V * G s.opposite p θ = _ from
    green_current_eq_normSq_inv_smul v m E η W hbar P p θ s V hη hW hP]
  exact norm_scaled_current_entry N s V (momentumSpinorPart v p θ) _ c i j
    hD (momentumSpinorPart_norm_le v p θ P hp)

/-- The finite-cutoff two-propagator Fourier map, multiplied by the disorder
strength, is eventually bounded uniformly in displacement and in the input vertex.
The compactness is in the scalar momentum-shell mass, not the displacement. -/
theorem eventually_norm_disorder_mul_fourierVertex_le
    (v m E ℏ P : ℝ) [NeZero ℏ] (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∃ C : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ s V r i j,
      ‖(q.1 : ℂ) * finiteCutoffContinuumBornDysonFourierVertex s V v m E q.2 q.1 ℏ P r i j‖ ≤
        C * ‖V‖ := by
  letI : NeZero v := ⟨hv⟩
  intro l
  let N (s : SpectralSide) (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator s v m E q.2 q.1 ℏ P
  let c := |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  obtain ⟨_, he⟩ := finiteCutoffBornDyson_ordered_fourierData v m E ℏ P hv hh hP hmetal hcut
  have hn (s : SpectralSide) : Tendsto (N s) (l.curry l)
      (nhds ((E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ)) :=
    (((he s).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((he s).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ))))
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E ℏ P hv hh hP hmetal hcut
  let B := fun q : ℝ × ℝ => (‖N .retarded q‖ + c) * (‖N .advanced q‖ + c) *
    finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 ℏ P
  obtain ⟨C, hC⟩ := (((((hn .retarded).norm.add_const c).mul
    ((hn .advanced).norm.add_const c)).mul hm).isBoundedUnder_le)
  change ∀ᶠ q : ℝ × ℝ in l.curry l, B q ≤ C at hC
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  refine ⟨max 0 C, ?_⟩
  filter_upwards [hC, hpos] with q hq hqpos
  intro s V r i j
  refine (norm_weightedFourier_current_le_shellMass v m E q.2 q.1 ℏ P s V r i j
    hqpos.2.ne' hqpos.1.le hP).trans ?_
  calc
    _ = B q * ‖V‖ := by dsimp only [B, N, c]; ring
    _ ≤ max 0 C * ‖V‖ := mul_le_mul_of_nonneg_right (hq.trans (le_max_right _ _)) (norm_nonneg _)

/-- Constant vertex subtraction commutes with the regulated two-Green Fourier map. -/
theorem finiteCutoffContinuumBornDysonFourierVertex_sub
    (s : SpectralSide) (U V : InternalSpace.PauliMatrix) (v m E η W ℏ P : ℝ) [NeZero ℏ] (r : Fin 2 → ℝ)
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    finiteCutoffContinuumBornDysonFourierVertex s (U - V) v m E η W ℏ P r =
      finiteCutoffContinuumBornDysonFourierVertex s U v m E η W ℏ P r -
      finiteCutoffContinuumBornDysonFourierVertex s V v m E η W ℏ P r := by
  let G := fun t p θ => finiteCutoffContinuumBornDysonGreenMatrix t v m
    (p * Real.cos θ) (p * Real.sin θ) E η W ℏ P
  ext i j
  let k := fun (A : InternalSpace.PauliMatrix) p θ => (G s p θ * A * G s.opposite p θ) i j
  have hc (A : InternalSpace.PauliMatrix) : Continuous (Function.uncurry (k A)) :=
    continuous_bornDyson_polar_sandwich s s.opposite A v m E η W ℏ P i j hη hW hP
  change finiteCutoffMomentumPolarInverseFourier ℏ P (k (U - V)) r =
    finiteCutoffMomentumPolarInverseFourier ℏ P (k U) r -
      finiteCutoffMomentumPolarInverseFourier ℏ P (k V) r
  simp only [k, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  exact finiteCutoffMomentumPolarInverseFourier_sub ℏ P r _ _ (hc U) (hc V)

/-- On the whole displacement plane, both disorder-normalized, diagonally dressed
current orientations are uniformly bounded, and the *unweighted* orientation error is
uniformly bounded. The limit order is external width first, then disorder. These
bounds do not give an integrable spatial tail or a bound for the two remaining Green
blocks of a crossed trace. -/
theorem eventually_uniformly_bounded_fourier_current_and_orientation
    (v m E hbar P : ℝ) [NeZero hbar] (s : Fin 2) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G := fun (q : ℝ × ℝ) side p θ => finiteCutoffContinuumBornDysonGreenMatrix side v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 hbar P
    let V := fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m E q.2 q.1 hbar P • InternalSpace.inPlanePauli s
    let J := fun (q : ℝ × ℝ) side r (i j : Fin 2) => finiteCutoffMomentumPolarInverseFourier hbar P
      (fun p θ => (G q side p θ * V q * G q side.opposite p θ) i j) r
    ∃ C : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ r i j,
      (∀ t, ‖(q.1 : ℂ) * J q t r i j‖ ≤ C) ∧
      ‖J q .retarded r i j - J q .advanced r i j‖ ≤ C := by
  letI : NeZero v := ⟨hv⟩
  intro l G V J
  let ex (side : SpectralSide) (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator side v m E q.2 q.1 hbar P
  let S₀ : InternalSpace.PauliMatrix := (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
  obtain ⟨hr, he⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have hx (side : SpectralSide) : Tendsto (ex side) (l.curry l) (nhds S₀) :=
    (((he side).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((he side).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ))))
  have hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have hV : Tendsto V (l.curry l) (nhds ((1 - κ)⁻¹ • InternalSpace.inPlanePauli s)) :=
    (tendsto_longitudinalLadderFactor hr hk).smul tendsto_const_nhds
  let c := |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  let M := fun q : ℝ × ℝ => finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P
  let B := fun q : ℝ × ℝ => ((‖ex .retarded q‖ + c) * ‖V q‖ * (‖ex .advanced q‖ + c)) * M q
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hv hh hP hmetal hcut
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  have hne : ∀ᶠ q : ℝ × ℝ in l.curry l, (q.1 : ℂ) ≠ 0 :=
    hpos.mono fun _ hq => Complex.ofReal_ne_zero.mpr hq.1.ne'
  have hjump : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ)⁻¹ • (ex .retarded q - ex .advanced q))
      (l.curry l) (nhds _) :=
    tendsto_disorderInv_smul_zeroMomentumNumerator_jump v m E hbar P hv hmetal hcut
  have hb : Tendsto B (l.curry l) (nhds _) :=
    (((((hx .retarded).norm.add_const c).mul hV.norm).mul ((hx .advanced).norm.add_const c)).mul hm)
  have hb' : Tendsto (fun q : ℝ × ℝ =>
      (2 * ‖(q.1 : ℂ)⁻¹ • (ex .retarded q - ex .advanced q)‖ * ‖V q‖ * (‖ex .advanced q‖ + c)) * M q)
      (l.curry l) (nhds _) :=
    ((((hjump.norm.const_mul 2).mul hV.norm).mul ((hx .advanced).norm.add_const c)).mul hm)
  obtain ⟨C, hC⟩ := (hb.max hb').isBoundedUnder_le
  change ∀ᶠ q : ℝ × ℝ in l.curry l, max (B q)
    ((2 * ‖(q.1 : ℂ)⁻¹ • (ex .retarded q - ex .advanced q)‖ * ‖V q‖ * (‖ex .advanced q‖ + c)) * M q) ≤ C at hC
  refine ⟨C, hC.mp ((hpos.and hne).mono fun q h => ?_)⟩
  have hposq := h.1
  have _hneq := h.2
  intro hq r i j
  constructor
  · intro t
    exact (norm_weightedFourier_current_le_shellMass v m E q.2 q.1 hbar P t (V q) r i j
      hposq.2.ne' hposq.1.le hP).trans (max_le_iff.mp hq).1
  · have ht := signedFourier_current_eq_sub v m E q.2 q.1 hbar P (V q) r i j hposq.2.ne' hposq.1.le hP
    have h := norm_weightedFourier_orientation_le_shellMass v m E q.2 q.1 hbar P (V q)
      r i j hposq.2.ne' hposq.1.le hP
    dsimp only at h ht
    simp only [Matrix.sub_apply] at h
    rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hposq.1] at h
    apply le_trans _ (max_le_iff.mp hq).2
    apply le_of_mul_le_mul_left _ hposq.1
    apply h.trans_eq
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hposq.1]
    dsimp only [ex, c, M]
    field_simp [hposq.1.ne']

/-- At a fixed metallic cutoff the diagonal-dressed orientation error is subleading
uniformly in the displacement: a single external disorder weight kills the Fourier
transform of the signed RA-minus-AR numerator. This is sequential in the two
regulators, not a joint limit. Uniform smallness on the plane is not an integrable
majorant there for the complete X/Ψ diagram. -/
theorem tendstoUniformly_weightedFourier_currentOrientation_ordered
    (v m E hbar P : ℝ) [NeZero hbar] (s i j : Fin 2) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G := fun (q : ℝ × ℝ) side p θ => finiteCutoffContinuumBornDysonGreenMatrix side v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 hbar P
    let V := fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m E q.2 q.1 hbar P • InternalSpace.inPlanePauli s
    let J := fun (q : ℝ × ℝ) side r => finiteCutoffMomentumPolarInverseFourier hbar P
      (fun p θ => (G q side p θ * V q * G q side.opposite p θ) i j) r
    TendstoUniformly (fun q : ℝ × ℝ => fun r => (q.1 : ℂ) * (J q .retarded r - J q .advanced r))
      (fun _ => 0) (l.curry l) := by
  letI : NeZero v := ⟨hv⟩
  intro l G V J
  obtain ⟨C, hC⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E hbar P s hv hh hP hmetal hcut
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) (nhds 0) :=
    (Filter.tendsto_fst.mono_left Filter.curry_le_prod).mono_right
      (show l ≤ nhds 0 from inf_le_left)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hsmall := (hw.norm.mul_const C).eventually (Iio_mem_nhds (by simpa using hε : ‖(0 : ℝ)‖ * C < ε))
  filter_upwards [hC, hsmall] with q hq hqsmall
  intro r
  rw [dist_comm, dist_zero_right, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left (hq r i j).2 (norm_nonneg _)).trans_lt hqsmall

/-- Uniform annular decay of the actual two-Green Pauli sandwich. At any width and nonnegative
disorder the normalized annulus is arbitrarily small relative to the total shell mass once the
physical observation radius is large. The threshold is independent of both regulators, both
current orientations, and the diagonal in-plane vertex. -/
private theorem eventually_weighted_annulus_fourier_current_le
    (v m E ℏ P a ε : ℝ) [NeZero ℏ] (ha : 0 < a) (haP : a ≤ P) (hh : 0 < ℏ) (hε : 0 < ε) :
    let G (η W : ℝ) t p θ := finiteCutoffContinuumBornDysonGreenMatrix t v m
      (p * Real.cos θ) (p * Real.sin θ) E η W ℏ P
    let N (η W : ℝ) t := finiteCutoffBornDysonZeroMomentumNumerator t v m E η W ℏ P
    let c := |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
    ∀ᶠ R : ℝ in atTop, ∀ (η W θ : ℝ) (t : SpectralSide) (s i j : Fin 2) (α : ℂ),
      η ≠ 0 → 0 ≤ W →
      let V := α • InternalSpace.inPlanePauli s
      let f p φ := (G η W t p φ * V * G η W t.opposite p φ) i j
      ‖(W : ℂ) * (finiteCutoffMomentumPolarInverseFourier ℏ P f (polarPoint2D R θ) -
        finiteCutoffMomentumPolarInverseFourier ℏ a f (polarPoint2D R θ))‖ ≤
        ε * ((‖N η W .retarded‖ + c) * ‖V‖ * (‖N η W .advanced‖ + c)) *
        finiteCutoffBornDysonWeightedShellMass v m E η W ℏ P := by
  intro G N c
  filter_upwards [eventually_norm_polarInverseFourier_annulus_le
    AngularHarmonics.quadraticModes a ℏ (2 * Real.pi * ε) ha hh
    (by positivity)] with R hR
  intro η W θ t s i j α hη hW V f
  have hP := ha.le.trans haP
  let D p := finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E η W ℏ P
  have _hD (p : ℝ) : Complex.normSq (D p) ≠ 0 :=
    (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E η W ℏ P hη hW hP)).ne'
  let k p := p / Complex.normSq (D p)
  let C := (‖N η W .retarded‖ + c) * ‖V‖ * (‖N η W .advanced‖ + c)
  let d p := C / Complex.normSq (D p)
  have hC : 0 ≤ C := by dsimp [C, c]; positivity
  have hμ : 0 ≤ momentumMeasurePrefactor ℏ := by unfold momentumMeasurePrefactor; positivity
  have hk : Continuous k := by
    have hd : Continuous D := by unfold D finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator; fun_prop
    exact continuous_id.div (Complex.continuous_normSq.comp hd) fun p =>
      (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
        .retarded v m p 0 E η W ℏ P hη hW hP)).ne'
  have hkd : (fun p => p * d p) = (fun p => C * k p) := by
    funext p; dsimp only [k, d]; ring
  have hf : Continuous (Function.uncurry f) :=
    continuous_bornDyson_polar_sandwich t t.opposite V v m E η W ℏ P i j hη hW hP
  let A (u : SpectralSide) (p : ℝ) := finiteCutoffContinuumBornDysonRadialPauliData u v m p E η W ℏ P
  let w : Fin 2 → ℂ := fun direction => if direction = s then α else 0
  have hV : w 0 • InternalSpace.pauliX + w 1 • InternalSpace.pauliY = V := by
    fin_cases s <;> simp [w, V, InternalSpace.inPlanePauli, InternalSpace.inPlanePauliAxis, InternalSpace.pauliBasis]
  let L p := InternalSpace.polarPauliInPlaneHarmonics
    (A t p).1 ((A t p).2 .x) ((A t p).2 .z) (A t.opposite p).1 ((A t.opposite p).2 .x) ((A t.opposite p).2 .z) w
  have he (p φ : ℝ) : f p φ =
      ((L p).mapRange (Matrix.entryLinearMap ℂ ℂ i j) (map_zero (Matrix.entryLinearMap ℂ ℂ i j))).fourierSum AngularHarmonics.quadraticModes φ := by
    dsimp only [f, G]
    rw [finiteCutoffContinuumBornDysonGreenMatrix_polar_eq,
      finiteCutoffContinuumBornDysonGreenMatrix_polar_eq, ← hV, InternalSpace.polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    simp [L, A, finiteCutoffContinuumBornDysonRadialPauliData,
      Finsupp.fourierSum_mapRange, Matrix.entryLinearMap_apply]
  have hdi : IntervalIntegrable (fun p => p * d p) volume a P := by
    rw [hkd]
    exact (hk.const_mul C).intervalIntegrable _ _
  have hF := hR P θ f d haP hf ⟨_, he⟩ hdi (by
    intro p hp φ
    have hp' : p ∈ Set.Icc 0 P := ⟨ha.le.trans hp.1.le, hp.2⟩
    dsimp only [f, G]
    rw [green_current_eq_normSq_inv_smul _ _ _ _ _ _ _ _ _ _ _ hη hW hP]
    exact norm_scaled_current_entry (N η W) t V (momentumSpinorPart v p φ) (Complex.normSq (D p))
      c i j (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
        .retarded v m p 0 E η W ℏ P hη hW hP)) (momentumSpinorPart_norm_le v p φ P hp'))
  rw [hkd, intervalIntegral.integral_const_mul] at hF
  have hka : 0 ≤ ∫ p in (0 : ℝ)..a, k p := intervalIntegral.integral_nonneg ha.le
    (fun p hp => div_nonneg hp.1 (Complex.normSq_nonneg _))
  have hkaP : (∫ p in a..P, k p) ≤ ∫ p in (0 : ℝ)..P, k p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 a) (hk.intervalIntegrable a P)]
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
  apply (mul_le_mul_of_nonneg_left hF hW).trans
  calc
    _ ≤ W * (momentumMeasurePrefactor ℏ * ((2 * Real.pi * ε) * (C * ∫ p in (0 : ℝ)..P, k p))) := by gcongr
    _ = _ := by
      rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hη, ite_eq_left hW, ite_eq_left hP]
      dsimp only [weightedMomentumMeasurePrefactor, C, k, D]
      ring

/-- At fixed metallic cutoff, the disorder-normalized diagonally dressed current tends
uniformly to zero outside large disks, with external width sent to zero before disorder.
The radius threshold is common to all observation angles, entries and both current
orientations. This current estimate alone is not an integral estimate for a crossed trace. -/
theorem eventually_small_exterior_weightedFourier_current_ordered
    (v m E ℏ P : ℝ) [NeZero ℏ] (s : Fin 2) (hv : v ≠ 0) (hh : 0 < ℏ) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) side p θ := finiteCutoffContinuumBornDysonGreenMatrix side v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 ℏ P
    let V (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m E q.2 q.1 ℏ P • InternalSpace.inPlanePauli s
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l,
      ∀ R ≥ R₀, ∀ (θ : ℝ) (t : SpectralSide) (i j : Fin 2),
      ‖(q.1 : ℂ) * finiteCutoffMomentumPolarInverseFourier ℏ P
        (fun p φ => (G q t p φ * V q * G q t.opposite p φ) i j) (polarPoint2D R θ)‖ ≤ ε := by
  letI : NeZero v := ⟨hv⟩
  intro l G V ε hε
  have hE : 0 < E := (abs_nonneg m).trans_lt hmetal
  have hΔ : 0 < E^2-m^2 := by nlinarith [mul_pos (sub_pos.mpr hmetal) (add_pos_of_pos_of_nonneg hE (abs_nonneg m)), sq_abs m]
  have hv2 := sq_pos_of_ne_zero hv
  have _ha : 0 ≤ (E^2-m^2)/(4*v^2) := by positivity
  let a := Real.sqrt ((E^2-m^2)/(4*v^2))
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hare : v^2*a^2 = (E^2-m^2)/4 := by
    dsimp only [a]; rw [Real.sq_sqrt (by positivity)]; field_simp [hv]
  have haShell : v^2*a^2 < E^2-m^2 := by linarith
  have haP : a ≤ P := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hP (by norm_num : (2 : ℕ) ≠ 0)) hv2
    linarith
  let N (t : SpectralSide) (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator t v m E q.2 q.1 ℏ P
  let S₀ : InternalSpace.PauliMatrix := (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
  obtain ⟨hr, he⟩ := finiteCutoffBornDyson_ordered_fourierData v m E ℏ P hv hh.ne' hP hmetal hcut
  have hx (t : SpectralSide) : Tendsto (N t) (l.curry l) (nhds S₀) :=
    (((he t).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((he t).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ))))
  have hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have hV : Tendsto V (l.curry l) (nhds ((1 - κ)⁻¹ • InternalSpace.inPlanePauli s)) :=
    (tendsto_longitudinalLadderFactor hr hk).smul tendsto_const_nhds
  let c := |v| * P * (‖InternalSpace.pauliX‖ + ‖InternalSpace.pauliY‖)
  let M (q : ℝ × ℝ) := finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 ℏ P
  let B (q : ℝ × ℝ) := ((‖N .retarded q‖ + c) * ‖V q‖ * (‖N .advanced q‖ + c)) * M q
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E ℏ P hv hh.ne' hP hmetal hcut
  have hb : Tendsto B (l.curry l) (nhds _) :=
    (((((hx .retarded).norm.add_const c).mul hV.norm).mul ((hx .advanced).norm.add_const c)).mul hm)
  obtain ⟨b, hb⟩ := hb.isBoundedUnder_le
  let K := max b 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  let τ := (ε/2)/K
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨R₀, hR⟩ := eventually_atTop.1 (eventually_weighted_annulus_fourier_current_le v m E ℏ P a τ ha haP hh hτ)
  obtain ⟨C, hlow⟩ := eventually_uniformly_bounded_subshell_fourier_current v m E ℏ P a hv hh.ne' hP ha.le hmetal hcut haShell
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) (nhds 0) :=
    (Filter.tendsto_fst.mono_left Filter.curry_le_prod).mono_right (show l ≤ nhds 0 from inf_le_left)
  have hsmall : ∀ᶠ q : ℝ × ℝ in l.curry l, q.1 * (C * ‖V q‖) < ε/2 :=
    (hw.mul (hV.norm.const_mul C)).eventually (Iio_mem_nhds (by simpa using (half_pos hε)))
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  refine ⟨R₀, ?_⟩
  filter_upwards [hb, hlow, hsmall, hpos] with q hB hlo hs hp
  intro R hr θ t i j
  let F (b : ℝ) := finiteCutoffMomentumPolarInverseFourier ℏ b
    (fun p φ => (G q t p φ * V q * G q t.opposite p φ) i j) (polarPoint2D R θ)
  have h₁ : ‖(q.1 : ℂ) * F a‖ ≤ ε/2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    exact (mul_le_mul_of_nonneg_left (hlo t (V q) _ i j) hp.1.le).trans hs.le
  have h₂ : ‖(q.1 : ℂ) * (F P - F a)‖ ≤ τ * B q := by
    calc
      _ ≤ τ * ((‖N .retarded q‖ + c) * ‖V q‖ * (‖N .advanced q‖ + c)) * M q :=
        hR R hr q.2 q.1 θ t s i j
          (finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P) hp.2.ne' hp.1.le
      _ = τ * B q := mul_assoc _ _ _
  calc
    ‖(q.1 : ℂ) * F P‖ = ‖(q.1 : ℂ) * (F P - F a) + (q.1 : ℂ) * F a‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₂ h₁)
    _ ≤ τ * K + ε/2 := add_le_add (mul_le_mul_of_nonneg_left (hB.trans (le_max_left b 1)) hτ.le) le_rfl
    _ = ε := by dsimp only [τ]; rw [div_mul_cancel₀ _ hK.ne']; ring

/-- At fixed displacement, the disorder - weighted diagonal Born–Dyson current approaches
the phase - weighted angular average of the clean on-shell numerator sandwich. Its scale is
the computed Born shell mass, with the diagonal ladder factor retained in the vertex.
This is the on-shell structure used in the leading current of
[Ado et al., Eq. (14)](https://arxiv.org/pdf/1504.03658#page=4), not an identification
of the complete finite-width conductivity. The limit sends external broadening to zero before disorder; the momentum cutoff remains
fixed and strictly above the positive Fermi momentum. Both RA and AR have this same limit. -/
theorem tendsto_weightedFourier_current_onShell_ordered
    (v m E ℏ P : ℝ) [NeZero ℏ] (s i j : Fin 2) (t : SpectralSide) (r : Fin 2 → ℝ)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) side p θ := finiteCutoffContinuumBornDysonGreenMatrix side v m
      (p * Real.cos θ) (p * Real.sin θ) E q.2 q.1 ℏ P
    let V (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor
      v m E q.2 q.1 ℏ P • InternalSpace.inPlanePauli s
    let p₀ := Real.sqrt ((E ^ 2 - m ^ 2) / v ^ 2)
    let S (θ : ℝ) := (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ + (((v * p₀ * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p₀ * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY)
    let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
    Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) * finiteCutoffMomentumPolarInverseFourier ℏ P
      (fun p θ => (G q t p θ * V q * G q t.opposite p θ) i j) r)
      (l.curry l) (nhds ((((2 * (E ^ 2 + m ^ 2))⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((dotProduct (polarPoint2D p₀ θ) r / ℏ : ℝ) : ℂ))) * (S θ * ((1 - κ)⁻¹ • InternalSpace.inPlanePauli s) * S θ) i j)) := by
  letI : NeZero v := ⟨hv⟩
  intro l G V p₀ S κ
  have hE : 0 < E := (abs_nonneg m).trans_lt hmetal
  have hΔ : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hv2 := sq_pos_of_ne_zero hv
  have hp₀ : 0 < p₀ := Real.sqrt_pos.2 (div_pos hΔ hv2)
  have hshell : v ^ 2 * p₀ ^ 2 = E ^ 2 - m ^ 2 := by
    dsimp only [p₀]
    rw [Real.sq_sqrt (div_nonneg hΔ.le hv2.le), mul_div_cancel₀ _ hv2.ne']
  let N (u : SpectralSide) (q : ℝ × ℝ) := finiteCutoffBornDysonZeroMomentumNumerator u v m E q.2 q.1 ℏ P
  let S₀ : InternalSpace.PauliMatrix := (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ
  obtain ⟨hr, he⟩ := finiteCutoffBornDyson_ordered_fourierData v m E ℏ P hv hh hP hmetal hcut
  have hn (u : SpectralSide) : Tendsto (N u) (l.curry l) (nhds S₀) :=
    (((he u).1.smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))).add
      ((he u).2.smul (tendsto_const_nhds (x := InternalSpace.pauliZ))))
  have hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  let V₀ : InternalSpace.PauliMatrix := (1 - κ)⁻¹ • InternalSpace.inPlanePauli s
  have hV : Tendsto V (l.curry l) (nhds V₀) :=
    (tendsto_longitudinalLadderFactor hr hk).smul tendsto_const_nhds
  let u (q : ℝ × ℝ) := (N t q, V q, N t.opposite q)
  let u₀ := (S₀, V₀, S₀)
  have hu : Tendsto u (l.curry l) (nhds u₀) := (hn t).prodMk_nhds (hV.prodMk_nhds (hn t.opposite))
  let D (q : ℝ × ℝ) (p : ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 ℏ P
  let A (q : ℝ × ℝ) := (D q 0).re
  have hA : Tendsto A (l.curry l) (nhds (E ^ 2 - m ^ 2)) := by
    have hh' := (Complex.continuous_re.tendsto _).comp (((he .retarded).1.pow 2).sub ((he .retarded).2.pow 2))
    simpa [A, D, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, Function.comp_def,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub] using hh'
  let μ := momentumMeasurePrefactor ℏ
  have hμ : 0 ≤ μ := by unfold μ momentumMeasurePrefactor; positivity
  let ρ (q : ℝ × ℝ) (p : ℝ) :=
    if Complex.normSq (D q p) = 0 then 0 else (q.1 * μ) * (p / Complex.normSq (D q p))
  have hdensity (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) (p : ℝ) : Complex.normSq (D q p) ≠ 0 :=
    (Complex.normSq_pos.mpr (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP)).ne'
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  have hcρ (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) : Continuous (ρ q) := by
    have hreg (p : ℝ) := hdensity q ⟨hW, hη⟩ p
    simp only [ρ, hreg, ite_false]
    have hd : Continuous (D q) := by unfold D finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator; fun_prop
    exact (continuous_id.div (Complex.continuous_normSq.comp hd) (hdensity q ⟨hW, hη⟩)).const_mul _
  have hρ : ∀ᶠ q in l.curry l, Continuous (ρ q) ∧ ∀ p ∈ Set.Icc 0 P, 0 ≤ ρ q p := by
    filter_upwards [hpos] with q hq
    refine ⟨hcρ q hq.1 hq.2, ?_⟩
    have hreg (p : ℝ) := hdensity q hq p
    simp only [ρ, hreg, ite_false]
    exact fun p hp => mul_nonneg (mul_nonneg hq.1.le hμ) (div_nonneg hp.1 (Complex.normSq_nonneg _))
  have hmass_eq (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) :
      finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 ℏ P / (2 * Real.pi) =
        ∫ p in (0 : ℝ)..P, ρ q p := by
    have _hreg (p : ℝ) := hdensity q hq p
    have _hi := (hcρ q hq.1 hq.2).intervalIntegrable (μ := volume) 0 P
    have hd : Continuous (D q) := by unfold D finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator; fun_prop
    have _hiD : IntervalIntegrable (fun p => p / Complex.normSq (D q p)) volume 0 P :=
      (continuous_id.div (Complex.continuous_normSq.comp hd) (hdensity q hq)).intervalIntegrable _ _
    have _hiMul := _hiD.const_mul (q.1 * μ)
    rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hq.2.ne', ite_eq_left hq.1.le, ite_eq_left hP]
    simp only [weightedMomentumMeasurePrefactor, ρ, hdensity q hq, ite_false]
    rw [intervalIntegral.integral_const_mul]
    dsimp only [D, μ]
    field_simp [Real.pi_ne_zero]
  have hm : Tendsto (fun q => ∫ p in (0 : ℝ)..P, ρ q p) (l.curry l)
      (nhds ((2 * (E ^ 2 + m ^ 2))⁻¹ / (2 * Real.pi))) :=
    ((tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E ℏ P hv hh hP hmetal hcut).div_const
      (2 * Real.pi)).congr' (hpos.mono hmass_eq)
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) (nhds 0) :=
    (Filter.tendsto_fst.mono_left Filter.curry_le_prod).mono_right (show l ≤ nhds 0 from inf_le_left)
  have hoff (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in l.curry l, ∀ p ∈ Set.Icc 0 P, δ ≤ dist p p₀ → ρ q p ≤ ε := by
    let c := (v ^ 2 * p₀ * δ) / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hcenter := hA.eventually (Metric.ball_mem_nhds _ hc)
    have hsmall : ∀ᶠ q : ℝ × ℝ in l.curry l, q.1 * (μ * (P / c ^ 2)) < ε :=
      (hw.mul_const _).eventually (Iio_mem_nhds (by simpa using hε))
    filter_upwards [hpos, hcenter, hsmall] with q hq haq hsq
    intro p hp hpδ
    have ha : |A q - (E ^ 2 - m ^ 2)| < c := by simpa only [Metric.mem_ball, Real.dist_eq] using haq
    have hDr : (D q p).re = A q - v ^ 2 * p ^ 2 := by
      dsimp [A, D, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]
      simp
    have hg : 2 * c ≤ |(E ^ 2 - m ^ 2) - v ^ 2 * p ^ 2| := by
      rw [← hshell, show v ^ 2 * p₀ ^ 2 - v ^ 2 * p ^ 2 = (v ^ 2 * (p + p₀)) * (p₀ - p) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hv2.le (add_nonneg hp.1 hp₀.le)), abs_sub_comm p₀ p]
      rw [Real.dist_eq] at hpδ
      dsimp only [c]
      have hp' : p₀ ≤ p + p₀ := le_add_of_nonneg_left hp.1
      have hg' := mul_le_mul (mul_le_mul_of_nonneg_left hp' hv2.le) hpδ
        hδ.le (mul_nonneg hv2.le (add_nonneg hp.1 hp₀.le))
      linarith
    have heq : (E ^ 2 - m ^ 2) - v ^ 2 * p ^ 2 = ((D q p).re) - (A q - (E ^ 2 - m ^ 2)) := by rw [hDr]; ring
    rw [heq] at hg
    have hre : c ≤ |(D q p).re| := by linarith [hg.trans (abs_sub _ _)]
    have hnorm : c ^ 2 ≤ Complex.normSq (D q p) := by
      have hsq' := pow_le_pow_left₀ hc.le hre 2
      rw [sq_abs] at hsq'
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (D q p).im]
    have hquot : p / Complex.normSq (D q p) ≤ P / c ^ 2 := div_le_div₀ hP hp.2 (sq_pos_of_pos hc) hnorm
    simp only [ρ, ite_eq_right (hdensity q hq p)]
    exact ((mul_le_mul_of_nonneg_left hquot (mul_nonneg hq.1.le hμ)).trans_eq
      (mul_assoc _ _ _)).trans hsq.le
  let phase (p θ : ℝ) := Complex.exp (Complex.I * (((dotProduct (polarPoint2D p θ) r / ℏ : ℝ) : ℂ)))
  let g (z : (InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix) × ℝ) (θ : ℝ) :=
    phase z.2 θ * ((z.1.1 + momentumSpinorPart v z.2 θ) * z.1.2.1 * (z.1.2.2 + momentumSpinorPart v z.2 θ)) i j
  have hg : Continuous (Function.uncurry g) := by
    simp only [g, phase, momentumSpinorPart, dotProduct, Fin.sum_univ_two,
      polarPoint2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have _hint (z : (InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix) × ℝ) :
      IntervalIntegrable (g z) volume 0 (2 * Real.pi) :=
    (hg.comp ((continuous_const (y := z)).prodMk continuous_id)).intervalIntegrable _ _
  let f (z : (InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix) × ℝ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), g z θ
  have hf : Continuous f :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * Real.pi)
  have _hi : IntervalIntegrable (fun θ => phase p₀ θ * (S θ * V₀ * S θ) i j) volume 0 (2 * Real.pi) :=
    (hg.comp ((continuous_const (y := (u₀,p₀))).prodMk continuous_id)).intervalIntegrable _ _
  have hi (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) :
      IntervalIntegrable (fun p => (ρ q p : ℂ) * f (u q,p)) volume 0 P :=
    ((Complex.continuous_ofReal.comp (hcρ q hq.1 hq.2)).mul
      (hf.comp ((continuous_const (y := u q)).prodMk continuous_id))).intervalIntegrable _ _
  have H := intervalIntegral.tendsto_integral_mul_of_concentration (l.curry l) 0 P p₀ hP ρ _ hρ hm hoff u u₀ hu f hf
  change Tendsto _ _ (nhds (_ * f (u₀,p₀)))
  apply H.congr'
  refine hpos.mono fun q hq => ?_
  symm
  change (q.1 : ℂ) * finiteCutoffMomentumPolarInverseFourier ℏ P
    (fun p θ => (G q t p θ * V q * G q t.opposite p θ) i j) r =
    ∫ p in (0 : ℝ)..P, (ρ q p : ℂ) * f (u q,p)
  rw [finiteCutoffMomentumPolarInverseFourier, ← mul_assoc, ← polarIntegral_const_mul,
    ← polarIntegral_eq_integral (hi q hq)]
  apply congrArg (polarIntegral P)
  funext p
  change (q.1 : ℂ) * (μ : ℂ) * (polarIntegral (2 * Real.pi) fun θ =>
    ((p : ℂ) * phase p θ) * (G q t p θ * V q * G q t.opposite p θ) i j) = _
  have _hreg := hdensity q hq p
  have ha (θ : ℝ) : ((p : ℂ) * phase p θ) * (G q t p θ * V q * G q t.opposite p θ) i j =
      ((p : ℂ) / (Complex.normSq (D q p) : ℂ)) * g (u q,p) θ := by
    rw [show G q t p θ * V q * G q t.opposite p θ = _ from
      green_current_eq_normSq_inv_smul v m E q.2 q.1 ℏ P p θ t (V q) hq.2.ne' hq.1.le hP]
    simp only [Matrix.smul_apply, smul_eq_mul, g, u, N, D, div_eq_mul_inv]
    ring
  simp_rw [ha]
  rw [polarIntegral_const_mul, polarIntegral_eq_integral (_hint (u q,p))]
  change _ = (ρ q p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (u q,p) θ
  simp only [ρ, ite_eq_right (hdensity q hq p), Complex.ofReal_mul, Complex.ofReal_div]
  ring


end

end QuantumTheory.Models.MassiveDirac
