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
      volume 0 P := by
  have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m E η W hbar P hη hW hP
  have hphase : Continuous (fun p : ℝ => Complex.I * ((p / hbar : ℝ) : ℂ)) := by fun_prop
  exact ((Complex.continuous_ofReal.mul hc).mul
    (hphase.mul ((continuous_polarFourierAngularKernel 1).comp (by fun_prop)))).intervalIntegrable _ _

/-- Finite-cutoff scalar resolvent Fourier transform, including its physical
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
        have _hD (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax hη hW hP
        have _hi := (continuous_bornDysonRadialGeneratorIntegrand
          side v m probeEnergy broadening disorderStrength hbar pMax radius hη hW hP).intervalIntegrable
            (μ := volume) 0 pMax
        (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
          ∫ p in (0 : ℝ)..pMax,
            (p : ℂ) *
              (finiteCutoffContinuumBornDysonDenominator
                side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
              polarFourierAngularKernel 0 (p * radius / hbar)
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
  have hD (p : ℝ) : massiveDiracDenominator v p 0
      (finiteCutoffContinuumBornEffectiveEnergy side v m probeEnergy broadening disorderStrength hbar pMax)
      (finiteCutoffContinuumBornEffectiveMass side v m probeEnergy broadening disorderStrength hbar pMax) ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hiD := radialGreen_deriv_integrable v
    (finiteCutoffContinuumBornEffectiveEnergy
      side v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMass
      side v m probeEnergy broadening disorderStrength hbar pMax)
    hbar pMax hD radius
  have h := radialGreenGenerator_hasDerivAt v
    (finiteCutoffContinuumBornEffectiveEnergy
      side v m probeEnergy broadening disorderStrength hbar pMax)
    (finiteCutoffContinuumBornEffectiveMass
      side v m probeEnergy broadening disorderStrength hbar pMax)
    hbar pMax hD radius
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  exact h

/-- Differentiability of the regulated generator at every signed radius. -/
theorem differentiableAt_bornDysonRadialGenerator
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    DifferentiableAt ℝ
      (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator side v m E η W hbar P) r := by
  have _hi := intervalIntegrable_bornDysonRadialGeneratorDeriv side v m E η W hbar P r hη hW hP
  exact (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
    side v m E η W hbar P r hη hW hP).differentiableAt

/-- The second derivative of the *physical* finite-cutoff radial Dyson
Green generator contains both the K0 and K2 Fourier harmonics. This
derivative is taken before removing cutoff or broadening. -/
theorem finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt_deriv
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
    have hk (n : ℕ) : Continuous (fun p : ℝ => polarFourierAngularKernel n (p * radius / hbar)) :=
      (continuous_polarFourierAngularKernel n).comp (by fun_prop)
    have hq : Continuous (fun p : ℝ => ((p / hbar : ℝ) : ℂ)) := by fun_prop
    have _hi := (((Complex.continuous_ofReal.mul hc).mul (continuous_const.mul hq :
      Continuous (fun p => Complex.I * ((p / hbar : ℝ) : ℂ)))).mul
      (hq.mul (((hk 0).add (hk 2)).const_mul (Complex.I / 2)))).intervalIntegrable
      (μ := volume) 0 pMax
    HasDerivAt
      (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax r))
      ((((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          ((p : ℂ) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
            (Complex.I * ((p / hbar : ℝ) : ℂ))) *
            (((p / hbar : ℝ) : ℂ) *
              ((Complex.I / 2) *
                (polarFourierAngularKernel 0 (p * radius / hbar) +
                  polarFourierAngularKernel 2 (p * radius / hbar)))))
      radius := by
  intro hc hk hq hi
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  exact hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel
    (fun p : ℝ => (p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)
    (Complex.continuous_ofReal.mul hc)
    (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) pMax hbar radius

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
  exact (hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hc) (momentumMeasurePrefactor hbar : ℂ)
      P hbar r).differentiableAt

/-- The traceless radial Hessian of the actual Dyson scalar generator
is precisely its K2 Fourier harmonic. Multiplication by the signed
radius avoids an artificial r ≠ 0 hypothesis; no asymptotic radial or
momentum integral is differentiated. -/
theorem finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_tracelessHessian
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hbroadening : broadening ≠ 0)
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
          deriv (deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
            side v m probeEnergy broadening disorderStrength hbar pMax r)) radius -
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening disorderStrength hbar pMax r) radius) =
      -(radius : ℂ) * (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..pMax,
          (p : ℂ) ^ 3 * polarFourierAngularKernel 2 (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  intro hc hk hi hd
  have _hd₁ := ((hasDerivAt_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hc) pMax hbar radius).const_mul
      ((momentumMeasurePrefactor hbar : ℝ) : ℂ)).differentiableAt
  have _hd₂ := (hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel _
    (Complex.continuous_ofReal.mul hc) (momentumMeasurePrefactor hbar : ℂ)
      pMax hbar radius).differentiableAt
  have _hi₂ := (((Complex.continuous_ofReal.pow 2).mul hk).mul
    (Complex.continuous_ofReal.mul hc)).intervalIntegrable (μ := volume) 0 pMax
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  have h := prefactor_integral_polarFourierZerothAngularKernel_tracelessHessian
    (fun p : ℝ => (p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹)
    (Complex.continuous_ofReal.mul hc)
    (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) pMax hbar radius hhbar
  refine h.trans ?_
  apply congrArg (fun z : ℂ => -(radius : ℂ) * (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  ring

/-- A model-local linearity bridge for radial Green coefficients. The
normalization is carried once by the scalar generator, while a constant
effective spectral coefficient factors outside the *finite* momentum
integral. Both the identity and the hypotheses are independent of the
Pauli channel that supplies `kernel`. -/
private theorem finiteCutoffContinuumBornDyson_radialKernel_eq_scaledGenerator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (coeff : ℂ) (kernel : ℝ → ℂ)
    (hkernel : ∀ p : ℝ, kernel p =
      coeff *
        ((p : ℂ) *
          (finiteCutoffContinuumBornDysonDenominator
            side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
          polarFourierAngularKernel 0 (p * radius / hbar))) :
    (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
      (∫ p in (0 : ℝ)..pMax, kernel p) =
      coeff * finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax radius := by
  have hcont : Continuous kernel := by
    refine continuous_const.mul ?_ |>.congr (fun p => (hkernel p).symm)
    exact (Complex.continuous_ofReal.mul
      (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
        side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)).mul
      ((continuous_polarFourierAngularKernel 0).comp (by fun_prop))
  simp_rw [hkernel]
  rw [intervalIntegral.integral_const_mul]
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  ring

/-- The diagonal scalar Green component is the effective Dyson energy
times the common radial scalar generator. -/
theorem finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_generator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornEffectiveEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax radius := by
  rw [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_radialKernel_integral
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  apply finiteCutoffContinuumBornDyson_radialKernel_eq_scaledGenerator
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  intro p
  dsimp [finiteCutoffContinuumBornDysonRadialGreenScalarKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonScalarCoefficient]
  rw [diracGreenReciprocal_of_ne_zero (finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)]
  ring

/-- The z-Pauli Green component is the effective Dyson mass times the
same scalar radial Fourier generator. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_z_eq_generator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .z
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      finiteCutoffContinuumBornEffectiveMass
        side v m probeEnergy broadening disorderStrength hbar pMax *
      finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
        side v m probeEnergy broadening disorderStrength hbar pMax radius := by
  rw [finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
    .z side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax]
  apply finiteCutoffContinuumBornDyson_radialKernel_eq_scaledGenerator
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  intro p
  dsimp [finiteCutoffContinuumBornDysonRadialGreenPauliKernel,
    finiteCutoffContinuumBornDysonRadialPauliData,
    finiteCutoffContinuumBornDysonPauliCoefficient,
    InternalSpace.pauliAxisComponent]
  rw [diracGreenReciprocal_of_ne_zero (finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)]
  ring

/-- At finite broadening and finite momentum cutoff, the in-plane radial
Green component is the radial derivative of the **same** scalar generator.
This exact first-order Dirac factorization retains the Fourier `ℏ` scale;
it does not use a Hankel function, infinite cutoff, or a contact-term
assumption. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_eq_deriv_generator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient (_hbar_ne := ⟨hhbar⟩) .x
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      (-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening disorderStrength hbar pMax r) radius := by
  letI : NeZero hbar := ⟨hhbar⟩
  have _hD (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hi := intervalIntegrable_bornDysonRadialGeneratorDeriv
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have _hk := intervalIntegrable_finiteCutoffContinuumBornDysonRadialGreenPauliKernel .x
    side v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  let d : ℝ → ℂ := fun p =>
    ((p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) *
    (Complex.I * ((p / hbar : ℝ) : ℂ) *
      polarFourierAngularKernel 1 (p * radius / hbar))
  let alpha : ℂ := -Complex.I * (((hbar * v : ℝ) : ℂ))
  have hratio (p : ℝ) :
      (((hbar * v : ℝ) : ℂ)) * ((p / hbar : ℝ) : ℂ) =
        (((v * p : ℝ) : ℂ)) := by
    push_cast
    field_simp [hhbar]
  have hpoint (p : ℝ) :
      finiteCutoffContinuumBornDysonRadialGreenPauliKernel .x
        side v m probeEnergy broadening disorderStrength hbar pMax radius p =
        alpha * d p := by
    dsimp [alpha, d, finiteCutoffContinuumBornDysonRadialGreenPauliKernel,
      finiteCutoffContinuumBornDysonRadialPauliData,
      finiteCutoffContinuumBornDysonPauliCoefficient,
      InternalSpace.pauliAxisComponent]
    rw [diracGreenReciprocal_of_ne_zero (_hD p), show (((v * p : ℝ) : ℂ)) =
      (((hbar * v : ℝ) : ℂ)) * ((p / hbar : ℝ) : ℂ) from (hratio p).symm]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hderiv := finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  rw [hderiv.deriv,
    finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_eq_radialKernel_integral
      .x side v m probeEnergy broadening disorderStrength hbar pMax radius
      hbroadening hdisorder hpMax]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  dsimp [alpha, d]
  ring

/-- The full finite-cutoff radial Born--Dyson Dirac Green matrix is generated
by a single scalar Fourier integral: the scalar and out-of-plane channels
multiply the generator, while the in-plane Dirac term differentiates it.
This is the exact matrix-level bridge needed before identifying the
scalar kernel with a branch-dependent Hankel/Y-Bessel boundary value. -/
theorem finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_eq_scalarGenerator
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix (_hbar_ne := ⟨hhbar⟩)
        side v m probeEnergy broadening disorderStrength hbar pMax radius =
      (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax *
        finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening disorderStrength hbar pMax radius) •
        (1 : InternalSpace.PauliMatrix) +
      ((-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        deriv (fun r : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening disorderStrength hbar pMax r) radius) •
        InternalSpace.pauliX +
      (finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax *
        finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening disorderStrength hbar pMax radius) •
        InternalSpace.pauliZ := by
  letI : NeZero hbar := ⟨hhbar⟩
  let G : InternalSpace.PauliMatrix := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
    side v m probeEnergy broadening disorderStrength hbar pMax radius
  have hs := finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_generator
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  have hx := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_x_eq_deriv_generator
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hhbar hbroadening hdisorder hpMax
  have hy := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_y_eq_zero
    side v m probeEnergy broadening disorderStrength hbar pMax radius
  have hz := finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_z_eq_generator
    side v m probeEnergy broadening disorderStrength hbar pMax radius
    hbroadening hdisorder hpMax
  calc
    _ = InternalSpace.pauliScalarCoefficient G • (1 : InternalSpace.PauliMatrix) +
        InternalSpace.pauliCombination (InternalSpace.pauliVectorCoefficient G) :=
      InternalSpace.eq_pauliAffine_coefficients G
    _ = _ := by
      rw [InternalSpace.pauliCombination_eq_components]
      simp only [← add_assoc]
      change
        finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
            side v m probeEnergy broadening disorderStrength hbar pMax radius •
            (1 : InternalSpace.PauliMatrix) +
          (finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .x
              side v m probeEnergy broadening disorderStrength hbar pMax radius) •
            InternalSpace.pauliX +
          (finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .y
              side v m probeEnergy broadening disorderStrength hbar pMax radius) •
            InternalSpace.pauliY +
          (finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .z
              side v m probeEnergy broadening disorderStrength hbar pMax radius) •
            InternalSpace.pauliZ = _
      rw [hs, hx, hy, hz]
      simp


end

end MassiveDirac
end Models
end QuantumTheory
