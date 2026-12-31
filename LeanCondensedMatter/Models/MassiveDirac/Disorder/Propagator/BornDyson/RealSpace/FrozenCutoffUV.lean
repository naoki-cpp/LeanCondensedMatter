import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.BesselJ
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGenerator

set_option linter.style.header false

/-!
# Radial Fourier ultraviolet limit at a fixed Born cutoff

The physical Born-Dyson spectral energy and mass at a **fixed** disorder
cutoff pRef are complex constants with respect to the *separate* outer
Fourier momentum cutoff. At nonzero broadening and nonnegative scalar
disorder, the proven invertibility of the Born-Dyson propagator excludes
real radial poles, so the explicit split-integral limit theorem applies.

The limit theorem identifies the outer-UV boundary of the *actual physical*
Born-Dyson Fourier kernel with its momentum normalization, not merely
an existential limit. It is not the diagonal limit pRef = outer -> ∞:
at nonzero disorder the unrenormalized Born spectral parameters
diverge, so the latter needs additional counterterms and uniform
estimates. It does not evaluate the crossed X conductivity.

This module also owns the clean (zero-disorder) diagonal-cutoff existence
results, using the explicit fixed-spectral Fourier UV boundary rather than
an independent low-momentum/tail existence proof.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- Canonical, fully specified UV value for the scalar radial Green
Fourier transform with the physical Born self-energy frozen at pRef.
The physical factor `momentumMeasurePrefactor hbar` occurs exactly once.
The split between zeroth and first harmonics is an auxiliary analytic device. -/
noncomputable def finiteCutoffContinuumBornDysonRadialFrozenUVValue
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar] (hhbar : hbar ≠ 0)
    (hv : v ≠ 0) (hradius : radius ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) : ℂ :=
  let energy := finiteCutoffContinuumBornEffectiveEnergy
    side v m probeEnergy broadening disorderStrength hbar pRef
  let mass := finiteCutoffContinuumBornEffectiveMass
    side v m probeEnergy broadening disorderStrength hbar pRef
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    RadialResolvent.fourierTransform v (radius / hbar) (energy ^ 2 - mass ^ 2) hv
      (div_ne_zero hradius hhbar) (by
        intro p
        change massiveDiracRadialDenominator v p energy mass ≠ 0
        dsimp only [energy, mass]
        rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
        exact finiteCutoffContinuumBornDysonDenominator_ne_zero
          side v m p 0 probeEnergy broadening disorderStrength hbar pRef hbroadening hdisorder hpRef)

private theorem intervalIntegrable_frozenRadialKernel
    (side : SpectralSide) (v m E η W hbar P r : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) (outer : ℝ) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * r / hbar) *
      (finiteCutoffContinuumBornDysonDenominator side v m p 0 E η W hbar P)⁻¹) volume 0 outer := by
  have hk : Continuous (fun p : ℝ => polarFourierAngularKernel 0 (p * r / hbar)) :=
    (continuous_polarFourierAngularKernel 0).comp (by fun_prop)
  exact ((Complex.continuous_ofReal.mul hk).mul
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      side v m E η W hbar P hη hW hP)).intervalIntegrable _ _

/-- At a frozen physical Born cutoff, the exact scalar Fourier Green
kernel converges to an **explicit** UV split-integral expression,
including its momentum measure. No `η -> 0`, `W -> 0`, self-energy
UV limit, or simultaneous cutoff limit is taken. -/
theorem finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) :
    have _hi := intervalIntegrable_frozenRadialKernel side v m probeEnergy broadening
      disorderStrength hbar pRef radius hbroadening hdisorder hpRef
    Filter.Tendsto
      (fun outer : ℝ => (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..outer,
          (p : ℂ) * polarFourierAngularKernel 0 (p * radius / hbar) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pRef)⁻¹)
      Filter.atTop (nhds
        (finiteCutoffContinuumBornDysonRadialFrozenUVValue
          side v m probeEnergy broadening disorderStrength hbar pRef radius hhbar hv hradius
          hbroadening hdisorder hpRef)) := by
  intro hi
  let energy := finiteCutoffContinuumBornEffectiveEnergy
    side v m probeEnergy broadening disorderStrength hbar pRef
  let mass := finiteCutoffContinuumBornEffectiveMass
    side v m probeEnergy broadening disorderStrength hbar pRef
  have hden (p : ℝ) :
      energy ^ 2 - mass ^ 2 - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
    change massiveDiracRadialDenominator v p
        (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pRef)
        (finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pRef) ≠ 0
    rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pRef
      hbroadening hdisorder hpRef
  have _hrad (p : ℝ) : massiveDiracRadialDenominator v p
      (finiteCutoffContinuumBornEffectiveEnergy
        side v m probeEnergy broadening disorderStrength hbar pRef)
      (finiteCutoffContinuumBornEffectiveMass
        side v m probeEnergy broadening disorderStrength hbar pRef) ≠ 0 := hden p
  have hlimit := RadialResolvent.tendsto_fourierIntegral_splitIntegral
    v (radius / hbar)
    (max (1 : ℝ) (2 * ‖energy ^ 2 - mass ^ 2‖ / v ^ 2))
    (energy ^ 2 - mass ^ 2) hv (div_ne_zero hradius hhbar) hden le_rfl
  refine (hlimit.const_mul (momentumMeasurePrefactor hbar : ℂ)).congr' ?_
  refine Filter.Eventually.of_forall fun outer => ?_
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [mul_div_assoc, ← finiteCutoffContinuumBornDysonDenominator_eq_radial]
  rfl


/-- On the clean (`disorderStrength = 0`) slice, the *actual* finite-cutoff
radial scalar Green generator converges when its Born and outer momentum
cutoffs increase together. This is a diagonal cutoff limit, unlike the
frozen-self-energy statement above: the dependence on `pMax` disappears
because the Born self-energy vanishes identically.

The conclusion is for nonzero real-space Fourier scale `radius / hbar`
and nonzero external broadening. It makes no claim for finite disorder. -/
theorem finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_zero_disorder_tendsto_atTop
    (side : SpectralSide)
    (v m probeEnergy broadening hbar radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0) :
    ∃ value : ℂ, Filter.Tendsto
      (fun pMax : ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hhbar⟩)
        side v m probeEnergy broadening 0 hbar pMax radius)
      Filter.atTop (nhds value) := by
  have _hi := intervalIntegrable_frozenRadialKernel side v m probeEnergy broadening
    0 hbar 0 radius hbroadening le_rfl le_rfl
  let value := finiteCutoffContinuumBornDysonRadialFrozenUVValue
    side v m probeEnergy broadening 0 hbar 0 radius hhbar hv hradius hbroadening le_rfl le_rfl
  refine ⟨value, ?_⟩
  have hlimit :=
    finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
      side v m probeEnergy broadening 0 hbar 0 radius
      hv hhbar hradius hbroadening (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  apply hlimit.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with pMax hpMax
  have _hi' := (continuous_bornDysonRadialGeneratorIntegrand side v m probeEnergy broadening
    0 hbar pMax radius hbroadening le_rfl hpMax).intervalIntegrable (μ := volume) 0 pMax
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator, radialGreenGenerator,
    dite_eq_left hbroadening,
    dite_eq_left (le_refl (0 : ℝ)), dite_eq_left hpMax]
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  have _hclean : pauliGreenDenominator side v m p 0 probeEnergy broadening ≠ 0 := by
    simpa only [finiteCutoffContinuumBornDysonDenominator_zero_disorder] using
      finiteCutoffContinuumBornDysonDenominator_ne_zero side v m p 0 probeEnergy broadening 0
        hbar pMax hbroadening le_rfl hpMax
  simp only [finiteCutoffContinuumBornDysonDenominator_zero_disorder]
  ring


/-- The clean diagonal ultraviolet limit of the common scalar generator
also controls the **physical** identity and z-Pauli coefficients of the
radial Green matrix. Both limits share the same generator limit and retain
the effective-energy/mass factors, which become the bare spectral center
and mass when the Born disorder strength is zero.

The in-plane derivative coefficient is not included: differentiating
an infinite-cutoff limit requires separate uniform estimates. -/
theorem finiteCutoffContinuumBornDysonRadialGreenScalarZ_zero_disorder_tendsto_atTop
    (side : SpectralSide)
    (v m probeEnergy broadening hbar radius : ℝ)
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0) :
    ∃ value : ℂ,
      Filter.Tendsto
        (fun pMax : ℝ => finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient (_hbar_ne := ⟨hhbar⟩)
          side v m probeEnergy broadening 0 hbar pMax radius)
        Filter.atTop (nhds (spectralParameter side probeEnergy broadening * value)) ∧
      Filter.Tendsto
        (fun pMax : ℝ => finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient (_hbar_ne := ⟨hhbar⟩) .z
          side v m probeEnergy broadening 0 hbar pMax radius)
        Filter.atTop (nhds ((m : ℂ) * value)) := by
  letI : NeZero hbar := ⟨hhbar⟩
  obtain ⟨value, hlimit⟩ :=
    finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_zero_disorder_tendsto_atTop
      side v m probeEnergy broadening hbar radius hv hhbar hradius hbroadening
  refine ⟨value, ?_, ?_⟩
  · apply (hlimit.const_mul (spectralParameter side probeEnergy broadening)).congr'
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with pMax hpMax
    rw [finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient_eq_generator
      side v m probeEnergy broadening 0 hbar pMax radius
      hbroadening (le_refl (0 : ℝ)) hpMax]
    simp [finiteCutoffContinuumBornEffectiveEnergy]
  · apply (hlimit.const_mul (m : ℂ)).congr'
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with pMax hpMax
    rw [finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient_z_eq_generator
      side v m probeEnergy broadening 0 hbar pMax radius
      hbroadening (le_refl (0 : ℝ)) hpMax]
    simp [finiteCutoffContinuumBornEffectiveMass]


/-- The same frozen-cutoff limit in the order-zero Fourier–Bessel basis. -/
theorem finiteCutoffContinuumBornDysonRadialFrozenBesselKernel_tendsto_uvValue
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hhbar : hbar ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) :
    have _hi := intervalIntegrable_frozenRadialKernel side v m probeEnergy broadening
      disorderStrength hbar pRef radius hbroadening hdisorder hpRef
    have _hb (outer : ℝ) : IntervalIntegrable (fun p : ℝ =>
        (p : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ)) *
          (finiteCutoffContinuumBornDysonDenominator
            side v m p 0 probeEnergy broadening disorderStrength hbar pRef)⁻¹) volume 0 outer := by
      simpa only [polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero] using _hi outer
    Filter.Tendsto
      (fun outer : ℝ => (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..outer,
          (p : ℂ) * (((2 * Real.pi : ℝ) : ℂ) *
            Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ)) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pRef)⁻¹)
      Filter.atTop (nhds
        (finiteCutoffContinuumBornDysonRadialFrozenUVValue
          side v m probeEnergy broadening disorderStrength hbar pRef radius hhbar hv hradius
          hbroadening hdisorder hpRef)) := by
  intro hi hb
  simpa only [polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero] using
    finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
      side v m probeEnergy broadening disorderStrength hbar pRef radius
      hv hhbar hradius hbroadening hdisorder hpRef

end

end QuantumTheory.Models.MassiveDirac
