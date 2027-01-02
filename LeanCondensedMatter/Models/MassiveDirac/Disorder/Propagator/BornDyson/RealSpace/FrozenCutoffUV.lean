import LeanCondensedMatter.Transport.Analysis.RadialFourier
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.BesselJ
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGreenFunction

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
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hradius : radius ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) : ℂ :=
  let energy := finiteCutoffContinuumBornEffectiveEnergy
    side v m probeEnergy broadening disorderStrength hbar pRef
  let mass := finiteCutoffContinuumBornEffectiveMass
    side v m probeEnergy broadening disorderStrength hbar pRef
  (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
    RadialResolvent.fourierTransform v (radius / hbar) (energy ^ 2 - mass ^ 2) hv
      (div_ne_zero hradius (NeZero.ne hbar)) (by
        intro p
        change massiveDiracRadialDenominator v p energy mass ≠ 0
        dsimp only [energy, mass]
        rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
        exact finiteCutoffContinuumBornDysonDenominator_ne_zero
          side v m p 0 probeEnergy broadening disorderStrength hbar pRef hbroadening hdisorder hpRef)

/-- At a frozen physical Born cutoff, the exact scalar Fourier Green
kernel converges to an **explicit** UV split-integral expression,
including its momentum measure. No `η -> 0`, `W -> 0`, self-energy
UV limit, or simultaneous cutoff limit is taken. -/
theorem finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) :
    Filter.Tendsto
      (fun outer => bornDysonScalarGreenFunction side v m probeEnergy broadening disorderStrength
        hbar pRef hbroadening hdisorder hpRef outer radius)
      Filter.atTop (nhds
        (finiteCutoffContinuumBornDysonRadialFrozenUVValue
          side v m probeEnergy broadening disorderStrength hbar pRef radius hv hradius
          hbroadening hdisorder hpRef)) := by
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
    (energy ^ 2 - mass ^ 2) hv (div_ne_zero hradius (NeZero.ne hbar)) hden le_rfl
  refine (hlimit.const_mul (momentumMeasurePrefactor hbar : ℂ)).congr' ?_
  refine Filter.Eventually.of_forall fun outer => ?_
  simp only [bornDysonScalarGreenFunction, radialFourierTransform_apply]
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [mul_div_assoc, ← finiteCutoffContinuumBornDysonDenominator_eq_radial]
  exact mul_right_comm _ _ _

/-- On the clean (`disorderStrength = 0`) slice, the *actual* finite-cutoff
radial scalar Green function converges when its Born and outer momentum
cutoffs increase together. This is a diagonal cutoff limit, unlike the
frozen-self-energy statement above: the dependence on `pMax` disappears
because the Born self-energy vanishes identically.

The conclusion is for nonzero real-space Fourier scale `radius / hbar`
and nonzero external broadening. It makes no claim for finite disorder. -/
theorem finiteCutoffBornDysonScalarGreenFunction_zero_disorder_tendsto_atTop
    (side : SpectralSide)
    (v m probeEnergy broadening hbar radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0) :
    ∃ value : ℂ, Filter.Tendsto
      (fun pMax : ℝ => finiteCutoffBornDysonScalarGreenFunction
        side v m probeEnergy broadening 0 hbar pMax radius)
      Filter.atTop (nhds value) := by
  let value := finiteCutoffContinuumBornDysonRadialFrozenUVValue
    side v m probeEnergy broadening 0 hbar 0 radius hv hradius hbroadening le_rfl le_rfl
  refine ⟨value, ?_⟩
  have hlimit :=
    finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
      side v m probeEnergy broadening 0 hbar 0 radius
      hv hradius hbroadening (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  apply hlimit.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with pMax hpMax
  simp only [finiteCutoffBornDysonScalarGreenFunction,
    dite_eq_left hbroadening, dite_eq_left (le_refl (0 : ℝ)), dite_eq_left hpMax,
    bornDysonScalarGreenFunction, radialFourierTransform_apply]
  apply congrArg (fun z : ℂ => (momentumMeasurePrefactor hbar : ℂ) * z)
  apply intervalIntegral.integral_congr
  intro p _
  have _hclean : pauliGreenDenominator side v m p 0 probeEnergy broadening ≠ 0 := by
    simpa only [finiteCutoffContinuumBornDysonDenominator_zero_disorder] using
      finiteCutoffContinuumBornDysonDenominator_ne_zero side v m p 0 probeEnergy broadening 0
        hbar pMax hbroadening le_rfl hpMax
  simp only [finiteCutoffContinuumBornDysonDenominator_zero_disorder]


/-- The clean diagonal ultraviolet limit of the common scalar Green function
also controls the **physical** identity and z-Pauli coefficients of the
radial Green matrix. Both limits share the same scalar limit and retain
the effective-energy/mass factors, which become the bare spectral center
and mass when the Born disorder strength is zero.

The in-plane derivative coefficient is not included: differentiating
an infinite-cutoff limit requires separate uniform estimates. -/
theorem finiteCutoffContinuumBornDysonRadialGreenScalarZ_zero_disorder_tendsto_atTop
    (side : SpectralSide)
    (v m probeEnergy broadening hbar radius : ℝ)
    (hv : v ≠ 0) [NeZero hbar] (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0) :
    ∃ value : ℂ,
      Filter.Tendsto
        (fun pMax : ℝ => finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient
          side v m probeEnergy broadening 0 hbar pMax radius)
        Filter.atTop (nhds (spectralParameter side probeEnergy broadening * value)) ∧
      Filter.Tendsto
        (fun pMax : ℝ => finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .z
          side v m probeEnergy broadening 0 hbar pMax radius)
        Filter.atTop (nhds ((m : ℂ) * value)) := by
  obtain ⟨value, hlimit⟩ :=
    finiteCutoffBornDysonScalarGreenFunction_zero_disorder_tendsto_atTop
      side v m probeEnergy broadening hbar radius hv hradius hbroadening
  let z := spectralParameter side probeEnergy broadening
  let G (P : ℝ) :=
    (finiteCutoffContinuumBornDysonRadialGreenScalarCoefficient side v m probeEnergy broadening 0 hbar P radius,
     finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .z side v m probeEnergy broadening 0 hbar P radius)
  suffices h : Filter.Tendsto G Filter.atTop (nhds (z * value, (m : ℂ) * value)) from
    ⟨value, h.fst_nhds, h.snd_nhds⟩
  apply ((hlimit.const_mul z).prodMk_nhds (hlimit.const_mul (m : ℂ))).congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with P hP
  have _hd := differentiableAt_finiteCutoffBornDysonScalarGreenFunction
    side v m probeEnergy broadening 0 hbar P radius hbroadening le_rfl hP
  have hc := bornDysonRadialGreenCoefficients_eq_scalarGreenFunction
    side v m probeEnergy broadening 0 hbar P radius hbroadening le_rfl hP
  simp [G, hc.1, hc.2.1, finiteCutoffContinuumBornEffectiveEnergy, finiteCutoffContinuumBornEffectiveMass, z]

/-- The same frozen-cutoff limit in the order-zero Fourier–Bessel basis. -/
theorem finiteCutoffContinuumBornDysonRadialFrozenBesselKernel_tendsto_uvValue
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pRef radius : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (hradius : radius ≠ 0)
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpRef : 0 ≤ pRef) :
    have _hb (outer : ℝ) : IntervalIntegrable (fun p : ℝ =>
        (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pRef)⁻¹ *
          (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ))) volume 0 outer := by
      simpa only [polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero] using
        (continuous_radialFourierIntegrand _ hbar
          (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial side v m probeEnergy
            broadening disorderStrength hbar pRef hbroadening hdisorder hpRef) radius).intervalIntegrable
              (μ := volume) 0 outer
    Filter.Tendsto
      (fun outer : ℝ => (((momentumMeasurePrefactor hbar : ℝ) : ℂ)) *
        ∫ p in (0 : ℝ)..outer,
          (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator
            side v m p 0 probeEnergy broadening disorderStrength hbar pRef)⁻¹ *
            (((2 * Real.pi : ℝ) : ℂ) * Complex.besselJ 0 ((p * radius / hbar : ℝ) : ℂ)))
      Filter.atTop (nhds
        (finiteCutoffContinuumBornDysonRadialFrozenUVValue
          side v m probeEnergy broadening disorderStrength hbar pRef radius hv hradius
          hbroadening hdisorder hpRef)) := by
  intro hb
  simpa only [bornDysonScalarGreenFunction, radialFourierTransform_apply,
    polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero] using
    finiteCutoffContinuumBornDysonRadialFrozenKernel_tendsto_uvValue
      side v m probeEnergy broadening disorderStrength hbar pRef radius
      hv hradius hbroadening hdisorder hpRef

end

end QuantumTheory.Models.MassiveDirac
