import LeanCondensedMatter.Models.MassiveDirac.Propagator.RadialGenerator
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.RadialGreen
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Scalar radial Fourier generator for the Born-Dyson Green function

A single scalar radial Fourier integral generates the finite-broadening
Born--Dyson Green matrix: its scalar and z-Pauli components are obtained by
multiplication by the effective energy and mass, while its radial derivative
reproduces the x-Pauli component with the physical Fourier factor
`-i ℏ v`. This reduction is exact at fixed finite momentum cutoff and
nonzero external broadening, before any ultraviolet, disorder, or
broadening limit. In particular, it does not assume an unformalized
second-kind Bessel or Hankel representation.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- The finite-width radial Fourier integrand is continuous on the whole signed
momentum line. In particular it is integrable up to the physical cutoff. -/
theorem continuous_bornDysonRadialGeneratorIntegrand
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    Continuous (fun p : ℝ => (p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator side v m p 0 E η W hbar P)⁻¹ *
      polarFourierAngularKernel 0 (p * r / hbar)) :=
  (Complex.continuous_ofReal.mul
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      side v m E η W hbar P hη hW hP)).mul
    ((continuous_polarFourierAngularKernel 0).comp (by fun_prop))

/-- The chain-rule factor in the first radial derivative preserves integrability
of the finite-width Fourier moment. -/
theorem intervalIntegrable_bornDysonRadialGeneratorDeriv
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator side v m p 0 E η W hbar P)⁻¹ *
      (Complex.I * ((p / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar)))
      volume 0 P :=
  radialGreen_deriv_integrable _ hbar P
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial side v m E η W hbar P hη hW hP) r

/-- Radial Fourier transform at fixed Born self-energy. Only the denominator
depends on the Born cutoff P. The signed integration endpoint outer can
vary independently, including in the fixed-self-energy UV limit. -/
noncomputable def bornDysonRadialGenerator
    (side : SpectralSide) (v m E η W hbar P : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) (outer : ℝ) : ℝ → ℂ :=
  have _hD (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 E η W hbar P hη hW hP
  radialGreenGenerator
    (fun p => (finiteCutoffContinuumBornDysonDenominator side v m p 0 E η W hbar P)⁻¹)
    hbar outer
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial side v m E η W hbar P hη hW hP)

/-- Equal Born and Fourier cutoffs for the scalar resolvent Fourier transform, including its physical
momentum measure. This is the scalar generator of the radial Dirac Green
matrix, not the coefficient of the identity matrix itself. It is extended by zero
outside the finite-width regime for use in limits. Its boundary value is taken
along positive widths. -/
noncomputable def finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ) : ℂ :=
  if hη : broadening ≠ 0 then
    if hW : 0 ≤ disorderStrength then
      if hP : 0 ≤ pMax then
        bornDysonRadialGenerator side v m probeEnergy broadening disorderStrength hbar pMax
          hη hW hP pMax radius
      else 0
    else 0
  else 0

/-- A continuous radial weight can be integrated against the R/A resolvent difference
by subtracting its two causal moments. This covers all finite-cutoff angular harmonics. -/
theorem finiteCutoffContinuumBornDyson_integral_radial_weight_mul_inv_sub
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (weight : ℝ → ℂ) (hweight : Continuous weight) :
    have hc (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have _hi (s : SpectralSide) := (hweight.mul (hc s)).intervalIntegrable (μ := volume) 0 pMax
    have _hdiff := (hweight.mul ((hc .retarded).sub (hc .advanced))).intervalIntegrable
      (μ := volume) 0 pMax
    (∫ p in (0 : ℝ)..pMax, weight p *
      ((finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
       (finiteCutoffContinuumBornDysonDenominator
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)) =
      (∫ p in (0 : ℝ)..pMax, weight p *
        (finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) -
      ∫ p in (0 : ℝ)..pMax, weight p *
        (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  intro hc hi hdiff
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (hi .retarded) (hi .advanced)

/-- Differentiation in the signed radial coordinate commutes with the
regulated scalar Green Fourier integral; the resulting channel is K₁. -/
theorem finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    have _hi := intervalIntegrable_bornDysonRadialGeneratorDeriv
      side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    HasDerivAt
      (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax r)
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          ((p : ℂ) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) *
            (Complex.I * ((p / hbar : ℝ) : ℂ) *
              polarFourierAngularKernel 1 (p * radius / hbar)))
      radius := by
  intro hi
  have _hD (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  exact radialGreenGenerator_hasDerivAt _ hbar pMax
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax) radius

/-- Differentiability of the regulated generator at every signed radius. -/
theorem differentiableAt_bornDysonRadialGenerator
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    DifferentiableAt ℝ
      (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator side v m E η W hbar P) r := by
  have _hi := intervalIntegrable_bornDysonRadialGeneratorDeriv side v m E η W hbar P r hη hW hP
  exact (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
    side v m E η W hbar P r hη hW hP).differentiableAt

/-- The first derivative of the regulated radial generator is differentiable
at every signed radius. -/
theorem differentiableAt_deriv_bornDysonRadialGenerator
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    DifferentiableAt ℝ
      (deriv (fun x => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator side v m E η W hbar P x)) r := by
  have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m E η W hbar P hη hW hP
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hη, dite_eq_left hW, dite_eq_left hP]
  exact (radialGreenGenerator_hasDerivAt_deriv _ hbar P hc r).differentiableAt

/-- The traceless radial Hessian of the actual Dyson scalar generator
is precisely its K2 Fourier harmonic. Multiplication by the signed
radius avoids an artificial r ≠ 0 hypothesis; no asymptotic radial or
momentum integral is differentiated. -/
theorem finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_tracelessHessian
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 2 (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel 2).comp (by fun_prop)
    have _hi := (((Complex.continuous_ofReal.pow 3).mul hk).mul hc).intervalIntegrable
      (μ := volume) 0 pMax
    have _hd := differentiableAt_deriv_bornDysonRadialGenerator
      side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
    (hbar : ℂ) ^ 2 *
      ((radius : ℂ) *
          deriv (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
            side v m probeEnergy broadening disorderStrength hbar pMax r)) radius -
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          side v m probeEnergy broadening disorderStrength hbar pMax r) radius) =
      -(radius : ℂ) * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  intro hc hk hi hd
  have _hd₁ := (radialGreenGenerator_hasDerivAt _ hbar pMax hc radius).differentiableAt
  have _hd₂ := (radialGreenGenerator_hasDerivAt_deriv _ hbar pMax hc radius).differentiableAt
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  exact radialGreenGenerator_tracelessHessian _ hbar pMax hc radius

/-- The three nonzero radial channels share the same Born resolvent profile.
The physical finite-cutoff matrix uses the Born cutoff as Fourier endpoint. -/
theorem bornDysonRadialGreenCoefficients_eq_generator
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    let F := fun x => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator side v m E η W hbar P x
    have _hd := differentiableAt_bornDysonRadialGenerator side v m E η W hbar P r hη hW hP
    finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient side v m E η W hbar P r =
        finiteCutoffContinuumBornEffectiveEnergy side v m E η W hbar P * F r ∧
      finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .z side v m E η W hbar P r =
        finiteCutoffContinuumBornEffectiveMass side v m E η W hbar P * F r ∧
      finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .x side v m E η W hbar P r =
        -Complex.I * ((hbar * v : ℝ) : ℂ) * deriv F r := by
  dsimp only
  have hn (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 E η W hbar P hη hW hP
  have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m E η W hbar P hη hW hP
  have _hs := radialGreen_moment_integrable _ hbar P r 0
    (fun _ => finiteCutoffContinuumBornEffectiveEnergy side v m E η W hbar P) continuous_const hc
  have _hz := radialGreen_moment_integrable _ hbar P r 0
    (fun _ => finiteCutoffContinuumBornEffectiveMass side v m E η W hbar P) continuous_const hc
  have _hx := radialGreen_moment_integrable _ hbar P r 1
    (fun p => ((v * p : ℝ) : ℂ)) (by fun_prop) hc
  have _hd := differentiableAt_bornDysonRadialGenerator side v m E η W hbar P r hη hW hP
  have _hF : DifferentiableAt ℝ (bornDysonRadialGenerator side v m E η W hbar P hη hW hP P) r :=
    (radialGreenGenerator_hasDerivAt _ hbar P hc r).differentiableAt
  have hrec (p : ℝ) := diracGreenReciprocal_of_ne_zero (hn p)
  have hp (a : InternalSpace.PauliAxis) :=
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      a side v m E η W hbar P r hη hW hP
  rw [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_radialKernel_integral
    side v m E η W hbar P r hη hW hP, hp .z, hp .x]
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hη, dite_eq_left hW, dite_eq_left hP,
    finiteCutoffContinuumBornDysonRadialGreenScalarKernel,
    finiteCutoffContinuumBornDysonRadialGreenPauliKernel, bornDysonRadialCoefficients,
    diracGreenPauliCoefficients, InternalSpace.pauliAxisComponent, hrec]
  exact ⟨radialGreenGenerator_diagonal _ hbar P hc r
      (finiteCutoffContinuumBornEffectiveEnergy side v m E η W hbar P),
    radialGreenGenerator_diagonal _ hbar P hc r
      (finiteCutoffContinuumBornEffectiveMass side v m E η W hbar P),
    radialGreenGenerator_inPlane _ hbar P hc r v⟩

/-- The full finite-cutoff radial Born--Dyson Dirac Green matrix is generated
by a single scalar Fourier integral: the scalar and out-of-plane channels
multiply the generator, while the in-plane Dirac term differentiates it.
This is the exact matrix-level bridge needed before identifying the
scalar kernel with a branch-dependent Hankel/Y-Bessel boundary value. -/
theorem finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_eq_scalarGenerator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax *
        finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          side v m probeEnergy broadening disorderStrength hbar pMax radius) •
        (1 : InternalSpace.PauliMatrix) +
      ((-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          side v m probeEnergy broadening disorderStrength hbar pMax r) radius) •
        InternalSpace.pauliX +
      (finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax *
        finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
          side v m probeEnergy broadening disorderStrength hbar pMax radius) •
        InternalSpace.pauliZ := by
  let G : InternalSpace.PauliMatrix := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
    side v m probeEnergy broadening disorderStrength hbar pMax radius
  obtain ⟨hs, hz, hx⟩ := bornDysonRadialGreenCoefficients_eq_generator
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hy := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_y_eq_zero
    side v m probeEnergy broadening disorderStrength hbar pMax radius
  exact radialGreenMatrix_eq_of_coefficients G _ _ v hbar radius _
    (differentiableAt_bornDysonRadialGenerator side v m probeEnergy broadening disorderStrength
      hbar pMax radius hbroadening hdisorder hpMax) hs hx hy hz


end

end MassiveDirac
end Models
end QuantumTheory
