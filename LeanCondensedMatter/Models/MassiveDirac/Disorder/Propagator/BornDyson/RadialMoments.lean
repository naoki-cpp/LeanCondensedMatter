import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-regulator Born-Dyson radial moments

Model-specific finite-cutoff radial integration laws for Born–Dyson denominators.
The single-pole logarithmic primitive, integrably weighted retarded–advanced
double-pole difference, and its logarithmic specialization are independent of a
particular conductivity or crossed diagram. The retarded–advanced moments are
consumed by Gaussian-crossed current harmonics, while the longitudinal same-side
RR/AA remainder retains its separate response-specific integral.
All identities retain finite broadening and cutoff without taking regulator limits.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport

/-- The finite-cutoff Born-Dyson single-pole radial integral is exactly
a difference of principal complex logarithms whenever the real part of
its effective spectral center is positive. Finite-`η` invertibility
excludes all real momentum poles and supplies the required nonzero
imaginary part of that center; no additional log-branch assumption is made.
This is before broadening and disorder limits. -/
theorem finiteBroadeningBornDyson_singlePoleRadialIntegral_eq_log_of_center_re_pos
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterRe : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          side v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    (∫ p in (0 : ℝ)..pMax,
      (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator
          side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) =
      -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        (Complex.log (finiteCutoffContinuumBornDysonDenominator
          side v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
          Complex.log (finiteCutoffContinuumBornDysonDenominator
            side v m 0 0 probeEnergy broadening disorderStrength hbar pMax)) := by
  let energy := finiteCutoffContinuumBornEffectiveEnergy
    side v m probeEnergy broadening disorderStrength hbar pMax
  let mass := finiteCutoffContinuumBornEffectiveMass
    side v m probeEnergy broadening disorderStrength hbar pMax
  have hkernel := Complex.continuous_ofReal.fun_mul
    (continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial side v m probeEnergy
      broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)
  have hden : ∀ p : ℝ, massiveDiracRadialDenominator v p energy mass ≠ 0 := by
    intro p
    rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  unfold massiveDiracRadialDenominator at hden
  have him := RadialResolvent.im_ne_zero_of_re_pos
    v (energy ^ 2 - mass ^ 2) hvelocity hcenterRe hden
  have _hradial : Continuous (fun p : ℝ =>
      (p : ℂ) * (energy ^ 2 - mass ^ 2 - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) := by
    simpa only [← finiteCutoffContinuumBornDysonDenominator_eq_radial,
      massiveDiracRadialDenominator] using hkernel
  have hlog := RadialResolvent.integral_eq_log
    v pMax (energy ^ 2 - mass ^ 2) hvelocity him
  simpa only [← finiteCutoffContinuumBornDysonDenominator_eq_radial,
    massiveDiracRadialDenominator] using hlog

/-- Every finite-cutoff radial moment of the Born-Dyson RA double pole
reduces, after multiplication by the momentum-independent spectral center gap,
to a single-retarded-minus-single-advanced moment. This holds for complex radial
weights integrable on the cutoff interval, including the Gaussian-crossed Fourier harmonics.
No division by the center gap or broadening/cutoff limit is used. -/
theorem finiteCutoffContinuumBornDysonRadial_ra_weighted_moment_mul_center_gap
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (weight : ℝ → ℂ) (hweight : IntervalIntegrable weight volume 0 pMax) :
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    (energyA ^ 2 - massA ^ 2 - (energyR ^ 2 - massR ^ 2)) *
        (∫ p in (0 : ℝ)..pMax, weight p *
          (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
            v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹) =
      ∫ p in (0 : ℝ)..pMax, weight p *
        ((finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
         (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) := by
  dsimp only
  have hc (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hdiff := hweight.mul_continuousOn ((hc .retarded).fun_sub (hc .advanced)).continuousOn
  have _hprod := hweight.mul_continuousOn
    (continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax).continuousOn
  let center := fun s => finiteCutoffContinuumBornEffectiveEnergy
    s v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
      finiteCutoffContinuumBornEffectiveMass s v m probeEnergy broadening disorderStrength hbar pMax ^ 2
  let d (p : ℝ) := ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have hn (s : SpectralSide) (p : ℝ) : center s - d p ≠ 0 := by
    simpa only [center, d, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator,
      zero_pow (by decide : 2 ≠ 0), add_zero] using
      finiteCutoffContinuumBornDysonDenominator_ne_zero s v m p 0 probeEnergy broadening
        disorderStrength hbar pMax hbroadening hdisorder hpMax
  have hd : Continuous d := by unfold d; fun_prop
  have hr (s : SpectralSide) : Continuous (fun p => (center s - d p)⁻¹) :=
    (continuous_const.sub hd).inv₀ (hn s)
  have _hdiffRadial := hweight.mul_continuousOn ((hr .retarded).fun_sub (hr .advanced)).continuousOn
  have _hprodRadial := hweight.mul_continuousOn ((hr .retarded).fun_mul (hr .advanced)).continuousOn
  simp only [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul, mul_inv,
    finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact RadialResolvent.center_sub_mul_integral_inv_mul _ _ 0 pMax d weight hd.continuousOn hweight
    (hn .retarded) (hn .advanced)

/-- At finite broadening and cutoff, the unweighted RA radial double-pole
moment reduces to logarithmic boundary values of the retarded and advanced
Dyson denominators. The spectral-center gap multiplies the moment, so the
identity does not silently assume that the gap is invertible. Positive real
parts of both spectral centers ensure the log-branch hypotheses by finite-η
Dyson invertibility. This is a radial building block, not an evaluation
of the nonzero-radius K0/K2 Fourier moments or an X/Psi conductivity. -/
theorem finiteCutoffContinuumBornDysonRadial_ra_pole_moment_mul_center_gap_eq_log
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterR : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re)
    (hcenterA : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    let energyR := finiteCutoffContinuumBornEffectiveEnergy
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let energyA := finiteCutoffContinuumBornEffectiveEnergy
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    let massR := finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax
    let massA := finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax
    (energyA ^ 2 - massA ^ 2 - (energyR ^ 2 - massR ^ 2)) *
        (∫ p in (0 : ℝ)..pMax,
          (p : ℂ) *
            (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
              v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹) =
      -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        ((Complex.log (finiteCutoffContinuumBornDysonDenominator
            .retarded v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
          Complex.log (finiteCutoffContinuumBornDysonDenominator
            .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax)) -
         (Complex.log (finiteCutoffContinuumBornDysonDenominator
            .advanced v m pMax 0 probeEnergy broadening disorderStrength hbar pMax) -
          Complex.log (finiteCutoffContinuumBornDysonDenominator
            .advanced v m 0 0 probeEnergy broadening disorderStrength hbar pMax))) := by
  have hmoment :=
    finiteCutoffContinuumBornDysonRadial_ra_weighted_moment_mul_center_gap
      v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax (fun p : ℝ => (p : ℂ))
      (Complex.continuous_ofReal.intervalIntegrable 0 pMax)
  have _hprod := Complex.continuous_ofReal.fun_mul
    (continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
      v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax)
  have hc (s : SpectralSide) := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    s v m probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  have _hdiff := Complex.continuous_ofReal.fun_mul ((hc .retarded).fun_sub (hc .advanced))
  have hint (s : SpectralSide) :=
    (Complex.continuous_ofReal.fun_mul (hc s)).intervalIntegrable (μ := volume) 0 pMax
  have hR := finiteBroadeningBornDyson_singlePoleRadialIntegral_eq_log_of_center_re_pos
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
    hvelocity hbroadening hdisorder hpMax hcenterR
  have hA := finiteBroadeningBornDyson_singlePoleRadialIntegral_eq_log_of_center_re_pos
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
    hvelocity hbroadening hdisorder hpMax hcenterA
  dsimp only at hmoment ⊢
  rw [hmoment]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hint .retarded) (hint .advanced), hR, hA]
  ring

end

end QuantumTheory.Models.MassiveDirac
