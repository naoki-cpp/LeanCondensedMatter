import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGreenFunction
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.IntegrationByParts

set_option linter.style.header false

/-!
# Born-Dyson specialization of the quadratic radial Fourier tail identity

Only the finite-regulator Born-Dyson denominator specialization is owned here. The
model-independent derivative, integration-by-parts and UV-limit results live in
`Math.Analysis.Fourier.RadialResolvent.IntegrationByParts`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory
open scoped Interval

private theorem continuous_radialFourierWeight (c : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel n (p * c)) :=
  Complex.continuous_ofReal.mul
    ((continuous_polarFourierAngularKernel n).comp (continuous_id.mul continuous_const))

private theorem intervalIntegrable_radialScalarKernel
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax c a b : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) volume a b := by
  have hi := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  exact ((continuous_radialFourierWeight c 0).mul hi).intervalIntegrable _ _

private theorem intervalIntegrable_radialScalarRemainder
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax c a b : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ ^ 2)) volume a b := by
  have hi := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    side v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  exact ((continuous_radialFourierWeight c 1).mul
    ((continuous_const.mul Complex.continuous_ofReal).mul (hi.pow 2))).intervalIntegrable _ _

/-- The finite-broadening Born-Dyson scalar Fourier kernel inherits the
exact ultraviolet integration-by-parts identity with the *physical*
retarded/advanced complex effective energy and mass, before any cutoff
or broadening limit. -/
theorem finiteCutoffContinuumBornDysonRadialScalarKernel_by_parts
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax c a b : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let D := fun p : ℝ => finiteCutoffContinuumBornDysonDenominator
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
    (Complex.I * (c : ℂ)) *
        (∫ p in a..b, (p : ℂ) *
          polarFourierAngularKernel 0 (p * c) * (D p)⁻¹) =
      ((b : ℂ) * polarFourierAngularKernel 1 (b * c) * (D b)⁻¹) -
      ((a : ℂ) * polarFourierAngularKernel 1 (a * c) * (D a)⁻¹) -
      (∫ p in a..b,
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) * (D p)⁻¹ ^ 2)) := by
  have hden (p : ℝ) :
      massiveDiracRadialDenominator v p
        (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax)
        (finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax) ≠ 0 := by
    rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hcenter (p : ℝ) :
      (finiteCutoffContinuumBornEffectiveEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax) ^ 2 -
      (finiteCutoffContinuumBornEffectiveMass
        side v m probeEnergy broadening disorderStrength hbar pMax) ^ 2 -
      ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
    simpa only [massiveDiracRadialDenominator] using hden p
  let center := (finiteCutoffContinuumBornEffectiveEnergy
      side v m probeEnergy broadening disorderStrength hbar pMax) ^ 2 -
    (finiteCutoffContinuumBornEffectiveMass
      side v m probeEnergy broadening disorderStrength hbar pMax) ^ 2
  have _hi : IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) volume a b := by
    simpa only [← finiteCutoffContinuumBornDysonDenominator_eq_radial,
      massiveDiracRadialDenominator, center] using intervalIntegrable_radialScalarKernel
        side v m probeEnergy broadening disorderStrength hbar pMax c a b hbroadening hdisorder hpMax
  have _hir : IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) * (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2))
      volume a b := by
    simpa only [← finiteCutoffContinuumBornDysonDenominator_eq_radial,
      massiveDiracRadialDenominator, center] using intervalIntegrable_radialScalarRemainder
        side v m probeEnergy broadening disorderStrength hbar pMax c a b hbroadening hdisorder hpMax
  have h := RadialResolvent.integral_fourierKernel_by_parts v c a b center (fun p _ => hcenter p)
  dsimp only
  simpa only [← finiteCutoffContinuumBornDysonDenominator_eq_radial,
    massiveDiracRadialDenominator, center] using h

end

end QuantumTheory.Models.MassiveDirac
