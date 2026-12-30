import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Bands
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Bastin.CleanLimit
import LeanCondensedMatter.Models.MassiveDirac.Bastin.RadialPairUniformBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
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
    band e v m p 0 radius broadening (fun _ => 1)).re

/-- Radial momentum density of the already-extracted clean interband Bastin-pair limit. -/
def radialCleanInterbandBastinPairLimitDensity
    (band : TwoBand) (e v m p : ℝ) : ℝ :=
  p * cleanInterbandBastinPairLimitDensity band e v m p 0

/-- Nonzero mass gives one admissible radius for all momenta. The limit is pointwise. -/
private theorem tendsto_radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius p : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) :
    Tendsto
      (fun broadening : ℝ =>
        radialInterbandBastinPairDensity band e v m radius p broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (radialCleanInterbandBastinPairLimitDensity band e v m p)) := by
  have hgap : radius < |interbandEnergyGap band v m p 0| :=
    radius_lt_abs_interbandEnergyGap_of_lt_two_mul_abs_mass
      band v m p 0 radius hradius
  have hpair :=
    tendsto_targetCenteredInterbandBastinPairIntegral_re_berryCurvature
      band e v m p 0 radius (fun _ => 1) hradiusPos hgap continuousOn_const
  rw [mul_one] at hpair
  unfold radialInterbandBastinPairDensity radialCleanInterbandBastinPairLimitDensity
  unfold cleanInterbandBastinPairLimitDensity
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
real broadening. -/
private theorem stronglyMeasurable_radialInterbandPoleIntegrand
    (band : TwoBand) (e v m broadening : ℝ) (hm : m ≠ 0) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        (Lorentzian.spectralKernel z.2 broadening : ℂ) *
          targetCenteredInterbandSpectatorCurrentFactor
            band e v m z.1 0 (z.2, broadening)) := by
  have _hm (p : ℝ) : (↑√(v ^ 2 * p ^ 2 + m ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have _he (p : ℝ) : √(energySq v m p 0) ≠ 0 := (energy_pos_of_mass_ne_zero v m p 0 hm).ne'
  by_cases hb : broadening = 0
  · subst broadening
    simpa [Lorentzian.spectralKernel] using
      (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ × ℝ => (0 : ℂ)))
  have _hd (x : ℝ) : broadening ^ 2 + x ^ 2 ≠ 0 := by positivity
  simp_rw [targetCenteredInterbandSpectatorCurrentFactor_radial_eq
    band e v m _ _ broadening (ne_of_gt (energy_pos_of_mass_ne_zero v m _ 0 hm))]
  apply Measurable.stronglyMeasurable
  simp only [Lorentzian.spectralKernel, ite_eq_right hb]
  unfold radialInterbandCurrentAmplitude interbandEnergyGap bandEnergy energy energySq
  measurability

/-- The radial target-centered Bastin pair is strongly measurable in radial momentum
for every signed width. -/
private theorem stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
    (band : TwoBand) (e v m radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) :
    StronglyMeasurable
      (fun p : ℝ =>
        targetCenteredInterbandBastinPairIntegral
          band e v m p 0 radius broadening (fun _ => 1)) := by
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
  simp_rw [targetCenteredInterbandBastinPairIntegral, Complex.ofReal_one, one_mul,
    bastinBandPairContribution,
    scalarBastinBandPairContribution_targetCentered, mul_assoc, intervalIntegral.integral_const_mul]
  simpa only [targetCenteredInterbandSpectatorCurrentFactor, interbandEnergyGap, mul_assoc,
    intervalIntegral.integral_of_le hab] using
    hIntegral.const_mul (-2 * Complex.I : ℂ)

/-- The explicit radial constant dominates the finite-broadening radial Bastin density pointwise on
`0 ≤ p ≤ pMax`. -/
private theorem norm_radialInterbandBastinPairDensity_le_dominatingConstant
    (band : TwoBand) (e v m radius pMax p broadening : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|)
    (hp : p ∈ Set.Icc (0 : ℝ) pMax) (hbroadening : 0 < broadening) :
    ‖radialInterbandBastinPairDensity
        band e v m radius p broadening‖ ≤
      radialInterbandBastinDominatingConstant e v m radius pMax := by
  have hpair := norm_targetCenteredInterbandBastinPairIntegral_radial_le
    band e v m p radius broadening (fun _ => 1) hradiusPos.le hradius hbroadening
    (fun _ _ => by simp)
  have hre := Complex.abs_re_le_norm
    (targetCenteredInterbandBastinPairIntegral
      band e v m p 0 radius broadening (fun _ => 1))
  unfold radialInterbandBastinPairDensity radialInterbandBastinDominatingConstant
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
  exact mul_le_mul hp.2 (hre.trans hpair) (abs_nonneg _) (hp.1.trans hp.2)

/-- The model-specific nonzero-mass bounds discharge all hypotheses of finite-radial dominated
convergence. Thus the finite-broadening radial momentum integral converges to the integral of the
clean local limit profile as `η → 0⁺`. -/
theorem tendsto_finiteRadialInterbandBastinPairIntegral
    (band : TwoBand) (e v m radius pMax : ℝ)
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
  · filter_upwards with broadening
    have hm : m ≠ 0 := by
      rintro rfl
      simp at hradius
      exact hradiusPos.not_ge hradius.le
    have hpair := stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
      band e v m radius broadening hm hradiusPos
    exact (stronglyMeasurable_id.mul
      (Complex.continuous_re.comp_stronglyMeasurable hpair)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (fun p hp =>
      norm_radialInterbandBastinPairDensity_le_dominatingConstant
        band e v m radius pMax p broadening hradiusPos hradius hp hbroadening)
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact ae_of_all _ fun p =>
      tendsto_radialInterbandBastinPairDensity
        band e v m radius p hradiusPos hradius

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
  unfold cleanInterbandBastinPairLimitDensity
  unfold cleanInterbandBastinPairRadialEnergyDensity
    radialBerryEnergyDensity
  rw [radialEnergyDerivative_eq hE]
  cases band <;>
    simp [berryCurvature_lower _ _ _ _ hE, berryCurvature_upper _ _ _ _ hE, bandSign] <;>
    field_simp [hE]

/-- The clean radial energy density is continuous on the positive-energy image of any radial
momentum interval when the mass is nonzero. -/
private theorem continuousOn_cleanInterbandBastinPairRadialEnergyDensity_image
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) :
    ContinuousOn (cleanInterbandBastinPairRadialEnergyDensity band e m)
      ((fun p : ℝ => energy v m p 0) '' [[(0 : ℝ), pMax]]) := by
  let s := (fun p : ℝ => energy v m p 0) '' [[(0 : ℝ), pMax]]
  have hId : ContinuousOn (fun x : ℝ => x) s := continuousOn_id
  have hpow : ContinuousOn (fun x : ℝ => x ^ (-2 : ℤ)) s :=
    hId.zpow₀ (-2) (fun x hx => Or.inl <| by
      rcases hx with ⟨p, _, rfl⟩
      exact ne_of_gt (energy_pos_of_mass_ne_zero v m p 0 hm))
  have hBerry : ContinuousOn (fun x : ℝ =>
      -(bandSign band * m / 2) * x ^ (-2 : ℤ)) s :=
    continuousOn_const.mul hpow
  exact continuousOn_const.mul hBerry

/-- The clean radial momentum integral equals the corresponding positive-energy shell integral.
This is the explicit formal version of `p dp = E dE / v²`. -/
theorem finiteRadialCleanInterbandBastinPairIntegral_eq_energyShell
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) (hpMax : 0 ≤ pMax) :
    finiteRadialCleanInterbandBastinPairIntegral band e v m pMax =
      cleanInterbandBastinPairEnergyShellIntegral
        band e m |m| (energy v m pMax 0) (.inl (abs_pos.mpr hm)) (abs_mass_le_energy _ _ _ _) := by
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
    (fun p _ => hasDerivAt_energy_radial v m p (energy_pos_of_mass_ne_zero v m p 0 hm).ne')
    (continuous_radialEnergyDerivative v m hm).continuousOn
    (continuousOn_cleanInterbandBastinPairRadialEnergyDensity_image
      band e v m pMax hm)
  have hzero : energy v m 0 0 = |m| := by
    unfold energy energySq
    simp [Real.sqrt_sq_eq_abs]
  simpa only [Function.comp_apply, hzero, cleanInterbandBastinPairEnergyShellIntegral] using hsub

end

end QuantumTheory.Models.MassiveDirac
