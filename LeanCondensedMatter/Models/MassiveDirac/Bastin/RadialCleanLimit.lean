import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Bastin.CleanLimit
import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialPairUniformBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Finite radial clean limit of the massive-Dirac Bastin pair

The mass-gap and uniform spectator estimates justify passing the positive zero-broadening
limit through the finite radial momentum integral by dominated convergence.
Joint measurability follows from the parameter-dependent energy-offset integral.

For nonzero mass the radial dispersion satisfies `dE/dp = v² p / E`.
Changing variables in the resulting clean momentum integral identifies it with the
positive-energy shell integral. The ultraviolet cutoff remains fixed throughout.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open Filter MeasureTheory Set

/-- Radial momentum density of the finite-broadening, target-centered interband Bastin pair. The
factor `p` is the two-dimensional radial Jacobian; the angular factor remains outside this density.
-/
def radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius p broadening : ℝ) : ℝ :=
  p * (targetCenteredInterbandBastinPairIntegral
    band e v m p 0 radius broadening).re

/-- Radial momentum density of the already-extracted clean interband Bastin-pair limit. -/
def radialCleanInterbandBastinPairLimitDensity
    (band : TwoBand) (e v m p : ℝ) : ℝ :=
  p * cleanInterbandBastinPairLimitDensity band e v m p 0

/-- Nonzero mass makes the fixed-window pointwise Bastin-pair limit uniform whenever one radius
satisfies `radius < 2|m|` at every radial momentum. -/
private theorem tendsto_radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius p : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) :
    Tendsto
      (fun broadening : ℝ =>
        radialInterbandBastinPairDensity band e v m radius p broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (radialCleanInterbandBastinPairLimitDensity band e v m p)) := by
  have hE : energy v m p 0 ≠ 0 :=
    ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm)
  have hgap : radius < |interbandEnergyGap band v m p 0| :=
    radius_lt_abs_interbandEnergyGap_of_lt_two_mul_abs_mass
      band v m p 0 radius hradius
  have hpair :=
    tendsto_targetCenteredInterbandBastinPairIntegral_re_berryCurvature
      band e v m p 0 radius hE hradiusPos hgap
  unfold radialInterbandBastinPairDensity radialCleanInterbandBastinPairLimitDensity
  rw [cleanInterbandBastinPairLimitDensity_eq]
  exact tendsto_const_nhds.mul hpair

/-- Finite radial momentum integral of the finite-broadening interband Bastin-pair density. -/
def finiteRadialInterbandBastinPairIntegral
    (band : TwoBand) (e v m radius pMax broadening : ℝ) : ℝ :=
  ∫ p in Set.Icc 0 pMax,
    radialInterbandBastinPairDensity band e v m radius p broadening

/-- Finite radial momentum integral of the clean interband Bastin-pair limit density. -/
def finiteRadialCleanInterbandBastinPairIntegral
    (band : TwoBand) (e v m pMax : ℝ) : ℝ :=
  ∫ p in Set.Icc 0 pMax,
    radialCleanInterbandBastinPairLimitDensity band e v m p

/-- Constant dominating function after attaching the radial Jacobian on `0 ≤ p ≤ pMax`. -/
private def radialInterbandBastinDominatingConstant
    (e v m radius pMax : ℝ) : ℝ :=
  pMax * radialInterbandBastinPairUniformBound e v m radius

/-- Joint strong measurability of the Lorentzian-weighted radial spectator integrand for every
strictly positive broadening. -/
private theorem stronglyMeasurable_radialInterbandPoleIntegrand
    (band : TwoBand) (e v m broadening : ℝ) (hm : m ≠ 0) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        (Lorentzian.spectralKernel z.2 broadening : ℂ) *
          targetCenteredInterbandSpectatorCurrentFactor
            band e v m z.1 0 (z.2, broadening)) := by
  have hfun :
      (fun z : ℝ × ℝ =>
        (Lorentzian.spectralKernel z.2 broadening : ℂ) *
          targetCenteredInterbandSpectatorCurrentFactor
            band e v m z.1 0 (z.2, broadening)) =
      (fun z : ℝ × ℝ =>
        (Lorentzian.spectralKernel z.2 broadening : ℂ) *
          (((((interbandEnergyGap band v m z.1 0 + z.2 : ℝ) : ℂ) +
              (broadening : ℂ) * Complex.I)⁻¹) ^ 2 +
            ((((interbandEnergyGap band v m z.1 0 + z.2 : ℝ) : ℂ) -
              (broadening : ℂ) * Complex.I)⁻¹) ^ 2) *
            radialInterbandCurrentAmplitude band e v m z.1) := by
    funext z
    rw [targetCenteredInterbandSpectatorCurrentFactor_radial_eq
      band e v m z.1 z.2 broadening
      (ne_of_gt (energy_pos_of_mass_ne_zero v m z.1 0 hm))]
    ring
  rw [hfun]
  apply Measurable.stronglyMeasurable
  unfold Lorentzian.spectralKernel
    radialInterbandCurrentAmplitude interbandEnergyGap bandEnergy energy energySq
  measurability

/-- For positive broadening the radial target-centered Bastin pair is strongly measurable as a
function of radial momentum. -/
private theorem stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
    (band : TwoBand) (e v m radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hbroadening : 0 < broadening) :
    StronglyMeasurable
      (fun p : ℝ =>
        targetCenteredInterbandBastinPairIntegral
          band e v m p 0 radius broadening) := by
  have hab : -radius ≤ radius := by linarith
  have hIntegral : StronglyMeasurable
      (fun p : ℝ =>
        ∫ offset : ℝ,
          (Lorentzian.spectralKernel offset broadening : ℂ) *
            targetCenteredInterbandSpectatorCurrentFactor
              band e v m p 0 (offset, broadening)
            ∂(volume.restrict (Set.Ioc (-radius) radius))) :=
    (stronglyMeasurable_radialInterbandPoleIntegrand
      band e v m broadening hm).integral_prod_right'
  simp_rw [targetCenteredInterbandBastinPairIntegral_eq_interbandBastinPoleIntegral
    band e v m _ 0 radius broadening hbroadening.ne']
  simpa only [interbandBastinPoleIntegral, interbandPoleRegularFactorIntegral,
    targetCenteredInterbandSpectatorCurrentFactor, intervalIntegral.integral_of_le hab] using
    hIntegral.const_mul (-2 * Complex.I : ℂ)

/-- The real radial Bastin density is strongly measurable for positive broadening. -/
private theorem stronglyMeasurable_radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hbroadening : 0 < broadening) :
    StronglyMeasurable
      (fun p : ℝ =>
        radialInterbandBastinPairDensity
          band e v m radius p broadening) := by
  unfold radialInterbandBastinPairDensity
  exact stronglyMeasurable_id.mul
    (Complex.continuous_re.comp_stronglyMeasurable
      (stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
        band e v m radius broadening hm hradiusPos hbroadening))

/-- The explicit radial constant dominates the finite-broadening radial Bastin density pointwise on
`0 ≤ p ≤ pMax`. -/
private theorem norm_radialInterbandBastinPairDensity_le_dominatingConstant
    (band : TwoBand) (e v m radius pMax p broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|)
    (hp : p ∈ Set.Icc (0 : ℝ) pMax) (hbroadening : 0 < broadening) :
    ‖radialInterbandBastinPairDensity
        band e v m radius p broadening‖ ≤
      radialInterbandBastinDominatingConstant e v m radius pMax := by
  have hpair := norm_targetCenteredInterbandBastinPairIntegral_radial_le
    band e v m p radius broadening hm hradiusPos hradius hbroadening
  have hre := Complex.abs_re_le_norm
    (targetCenteredInterbandBastinPairIntegral
      band e v m p 0 radius broadening)
  have hre' :
      |(targetCenteredInterbandBastinPairIntegral
          band e v m p 0 radius broadening).re| ≤
        radialInterbandBastinPairUniformBound e v m radius :=
    hre.trans hpair
  have hB := radialInterbandBastinPairUniformBound_nonneg e v m radius
  unfold radialInterbandBastinPairDensity radialInterbandBastinDominatingConstant
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
  calc
    p * |(targetCenteredInterbandBastinPairIntegral
        band e v m p 0 radius broadening).re| ≤
      p * radialInterbandBastinPairUniformBound e v m radius :=
        mul_le_mul_of_nonneg_left hre' hp.1
    _ ≤ pMax * radialInterbandBastinPairUniformBound e v m radius :=
      mul_le_mul_of_nonneg_right hp.2 hB

/-- The model-specific nonzero-mass bounds discharge all hypotheses of finite-radial dominated
convergence. Thus the finite-broadening radial momentum integral converges to the integral of the
clean local limit profile as `η → 0⁺`. -/
theorem tendsto_finiteRadialInterbandBastinPairIntegral
    (band : TwoBand) (e v m radius pMax : ℝ)
    (hm : m ≠ 0)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) :
    Tendsto
      (fun broadening : ℝ =>
        finiteRadialInterbandBastinPairIntegral
          band e v m radius pMax broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteRadialCleanInterbandBastinPairIntegral band e v m pMax)) := by
  unfold finiteRadialInterbandBastinPairIntegral finiteRadialCleanInterbandBastinPairIntegral
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => radialInterbandBastinDominatingConstant e v m radius pMax)
  · filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
    exact (stronglyMeasurable_radialInterbandBastinPairDensity
      band e v m radius broadening hm hradiusPos hbroadening).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (fun p hp =>
      norm_radialInterbandBastinPairDensity_le_dominatingConstant
        band e v m radius pMax p broadening hm hradiusPos hradius hp hbroadening)
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact ae_of_all _ fun p =>
      tendsto_radialInterbandBastinPairDensity
        band e v m radius p hm hradiusPos hradius

open QuantumTheory.TwoBand
open scoped Interval

/-- The radial clean pair density is the energy-coordinate density times `dE/dp`. -/
theorem radialCleanInterbandBastinPairLimitDensity_eq_energyDensity_mul_deriv
    (band : TwoBand) (e v m p : ℝ) (hm : m ≠ 0) :
    radialCleanInterbandBastinPairLimitDensity band e v m p =
      cleanInterbandBastinPairRadialEnergyDensity band e m (energy v m p 0) *
        radialEnergyDerivative v m p := by
  have hE : energy v m p 0 ≠ 0 :=
    ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm)
  unfold radialCleanInterbandBastinPairLimitDensity
  rw [cleanInterbandBastinPairLimitDensity_eq]
  unfold cleanInterbandBastinPairRadialEnergyDensity
    radialBerryEnergyDensity radialEnergyDerivative
  cases band <;>
    simp [berryCurvature_lower, berryCurvature_upper, bandSign] <;>
    field_simp [hE]

/-- The clean radial energy density is continuous on the positive-energy image of any radial
momentum interval when the mass is nonzero. -/
private theorem continuousOn_cleanInterbandBastinPairRadialEnergyDensity_image
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) :
    ContinuousOn (cleanInterbandBastinPairRadialEnergyDensity band e m)
      ((fun p : ℝ => energy v m p 0) '' [[(0 : ℝ), pMax]]) := by
  unfold cleanInterbandBastinPairRadialEnergyDensity radialBerryEnergyDensity
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  have hId : ContinuousOn (fun x : ℝ => x)
      ((fun p : ℝ => energy v m p 0) '' [[(0 : ℝ), pMax]]) := continuousOn_id
  exact hId.zpow₀ (-2) (fun x hx => Or.inl <| by
    rcases hx with ⟨p, _, rfl⟩
    exact ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm))

/-- The clean radial momentum integral equals the corresponding positive-energy shell integral.
This is the explicit formal version of `p dp = E dE / v²`. -/
theorem finiteRadialCleanInterbandBastinPairIntegral_eq_energyShell
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) (hpMax : 0 ≤ pMax) :
    finiteRadialCleanInterbandBastinPairIntegral band e v m pMax =
      cleanInterbandBastinPairEnergyShellIntegral
        band e m |m| (energy v m pMax 0) := by
  unfold finiteRadialCleanInterbandBastinPairIntegral
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hpMax]
  simp_rw [radialCleanInterbandBastinPairLimitDensity_eq_energyDensity_mul_deriv
    band e v m _ hm]
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := pMax)
    (f := fun p : ℝ => energy v m p 0)
    (f' := radialEnergyDerivative v m)
    (g := cleanInterbandBastinPairRadialEnergyDensity band e m)
    (fun p _ => hasDerivAt_energy_radial v m p hm)
    (continuous_radialEnergyDerivative v m hm).continuousOn
    (continuousOn_cleanInterbandBastinPairRadialEnergyDensity_image
      band e v m pMax hm)
  rw [show
    (∫ p in (0 : ℝ)..pMax,
      cleanInterbandBastinPairRadialEnergyDensity band e m (energy v m p 0) *
        radialEnergyDerivative v m p) =
      ∫ ε in energy v m 0 0..energy v m pMax 0,
        cleanInterbandBastinPairRadialEnergyDensity band e m ε by
    simpa only [Function.comp_apply] using hsub]
  unfold cleanInterbandBastinPairEnergyShellIntegral
  have hzero : energy v m 0 0 = |m| := by
    unfold energy energySq
    simp [Real.sqrt_sq_eq_abs]
  rw [hzero]

end

end QuantumTheory.Models.MassiveDirac
