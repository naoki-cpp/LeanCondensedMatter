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
import Mathlib.Topology.Order.AtTopBotIxx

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

open QuantumTheory.Transport QuantumTheory.TwoBand
open Filter MeasureTheory Set

/-- Radial momentum density of the finite-broadening, target-centered interband Bastin pair. The
factor `p` is the two-dimensional radial Jacobian; the angular factor remains outside this density.
-/
def radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius p broadening : ℝ) : ℝ :=
  p * (targetCenteredInterbandBastinPairIntegral
    band e v m p 0 radius broadening (fun _ => 1) intervalIntegrable_const).re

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

/-- Constant dominating function after attaching the radial Jacobian on `0 ≤ p ≤ pMax`. -/
private def radialInterbandBastinDominatingConstant
    (e v m radius pMax : ℝ) (hradius : radius < 2 * |m|) : ℝ :=
  pMax * radialInterbandBastinPairUniformBound e v m radius hradius

/-- Joint strong measurability of the Lorentzian-weighted radial spectator integrand for every
real broadening. -/
private theorem stronglyMeasurable_radialInterbandPoleIntegrand
    (band : TwoBand) (e v m broadening : ℝ) (hm : m ≠ 0) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        (Lorentzian.spectralKernel z.2 broadening : ℂ) *
          targetCenteredInterbandSpectatorCurrentFactor
            band e v m z.1 0 (z.2, broadening)) := by
  by_cases hb : broadening = 0
  · subst broadening
    simpa [Lorentzian.spectralKernel] using
      (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ × ℝ => (0 : ℂ)))
  have hE (p : ℝ) := (energy_pos_of_mass_ne_zero v m p 0 hm).ne'
  have henergy : Continuous (fun p : ℝ => energy v m p 0) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hasDerivAt_energy_radial v m p (hE p)).continuousAt
  have hg : Continuous (fun z : ℝ × ℝ =>
      ((interbandEnergyGap band v m z.1 0 + z.2 : ℝ) : ℂ)) := by
    unfold interbandEnergyGap bandEnergy
    fun_prop
  have hp (x : ℝ) : (x : ℂ) + broadening * Complex.I ≠ 0 :=
    fun h => hb (by simpa using congrArg Complex.im h)
  have hn (x : ℝ) : (x : ℂ) - broadening * Complex.I ≠ 0 :=
    fun h => hb (by simpa using congrArg Complex.im h)
  have ha : Continuous (fun z : ℝ × ℝ =>
      radialInterbandCurrentAmplitude band e v m z.1 (hE z.1)) := by
    unfold radialInterbandCurrentAmplitude
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (henergy.comp continuous_fst) (fun z => hE z.1)))).mul continuous_const
  simp_rw [targetCenteredInterbandSpectatorCurrentFactor_radial_eq
    band e v m _ _ broadening (hE _) hb]
  have hk : Continuous (fun z : ℝ × ℝ => (Lorentzian.spectralKernel z.2 broadening : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Lorentzian.continuous_spectralKernel_fixed_broadening broadening hb).comp continuous_snd)
  have hR := (hg.add_const ((broadening : ℂ) * Complex.I)).inv₀ fun _ => hp _
  have hA := (hg.fun_sub (continuous_const (y := (broadening : ℂ) * Complex.I))).inv₀ fun _ => hn _
  exact (hk.mul (((hR.pow 2).add (hA.pow 2)).mul ha)).stronglyMeasurable

/-- At positive width the offset kernel is continuous and its integral is strongly
measurable in radial momentum. -/
private theorem stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
    (band : TwoBand) (e v m radius broadening : ℝ)
    (hm : m ≠ 0) (hradiusPos : 0 < radius) (hbroadening : 0 < broadening) :
    StronglyMeasurable
      (fun p : ℝ =>
        targetCenteredInterbandBastinPairIntegral
          band e v m p 0 radius broadening (fun _ => 1) intervalIntegrable_const) := by
  have hab : -radius ≤ radius := by linarith
  have hfactor (p : ℝ) : Continuous (fun offset : ℝ =>
      targetCenteredInterbandSpectatorCurrentFactor band e v m p 0 (offset, broadening)) :=
    continuous_interbandPoleRegularFactor_fixed_broadening
      (interbandEnergyGap band v m p 0) broadening
      (bandCurrentBlockTrace 0 1 band (oppositeBand band) e v m p 0)
      (bandCurrentBlockTrace 1 0 band (oppositeBand band) e v m p 0)
      hbroadening.ne'
  have hkernel (p : ℝ) := (Complex.continuous_ofReal.comp
    (Lorentzian.continuous_spectralKernel_fixed_broadening broadening hbroadening.ne')).fun_mul
      (hfactor p)
  have _hi (p : ℝ) := (hkernel p).integrableOn_Ioc (a := -radius) (b := radius) (μ := volume)
  have hIntegral : StronglyMeasurable
      (fun p : ℝ =>
        ∫ offset : ℝ,
          (Lorentzian.spectralKernel offset broadening : ℂ) *
            targetCenteredInterbandSpectatorCurrentFactor
              band e v m p 0 (offset, broadening)
            ∂(volume.restrict (Set.Ioc (-radius) radius))) :=
    (stronglyMeasurable_radialInterbandPoleIntegrand
      band e v m broadening hm).integral_prod_right'
  have hraw (p offset : ℝ) :
      ((1 : ℝ) : ℂ) * bastinBandPairContribution 0 1 (oppositeBand band) band e v m p 0
        (bandEnergy band v m p 0 + offset) broadening =
      (-2 * Complex.I) * ((Lorentzian.spectralKernel offset broadening : ℂ) *
        targetCenteredInterbandSpectatorCurrentFactor band e v m p 0 (offset, broadening)) := by
    simp only [Complex.ofReal_one, one_mul, bastinBandPairContribution,
      scalarBastinBandPairContribution_targetCentered _ _ _ _ _ _ hbroadening.ne',
      targetCenteredInterbandSpectatorCurrentFactor, interbandEnergyGap, mul_assoc]
  have _hraw (p : ℝ) : Continuous (fun x : ℝ =>
      ((1 : ℝ) : ℂ) * bastinBandPairContribution 0 1 (oppositeBand band) band e v m p 0
        (bandEnergy band v m p 0 + x) broadening) := by
    simp_rw [hraw]
    exact (hkernel p).const_mul (-2 * Complex.I)
  simp_rw [targetCenteredInterbandBastinPairIntegral, hraw,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
  exact hIntegral.const_mul (-2 * Complex.I : ℂ)

/-- The explicit radial constant dominates the finite-broadening radial Bastin density pointwise on
`0 ≤ p ≤ pMax`. -/
private theorem norm_radialInterbandBastinPairDensity_le_dominatingConstant
    (band : TwoBand) (e v m radius pMax p broadening : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|)
    (hp : p ∈ Set.Icc (0 : ℝ) pMax) (hbroadening : 0 < broadening) :
    ‖radialInterbandBastinPairDensity
        band e v m radius p broadening‖ ≤
      radialInterbandBastinDominatingConstant e v m radius pMax hradius := by
  have hpair := norm_targetCenteredInterbandBastinPairIntegral_radial_le
    band e v m p radius broadening (fun _ => 1) hradiusPos.le hradius hbroadening
    intervalIntegrable_const (fun _ _ => by simp)
  have hre := Complex.abs_re_le_norm
    (targetCenteredInterbandBastinPairIntegral
      band e v m p 0 radius broadening (fun _ => 1) intervalIntegrable_const)
  unfold radialInterbandBastinPairDensity radialInterbandBastinDominatingConstant
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
  exact mul_le_mul hp.2 (hre.trans hpair) (abs_nonneg _) (hp.1.trans hp.2)

private theorem mass_ne_zero_of_radial_window {radius m : ℝ}
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) : m ≠ 0 := by
  rintro rfl
  simp at hradius
  exact hradiusPos.not_ge hradius.le

/-- The finite radial measure and the uniform spectator estimate give absolute integrability
at each positive broadening. -/
private theorem integrableOn_radialInterbandBastinPairDensity
    (band : TwoBand) (e v m radius pMax broadening : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) (hbroadening : 0 < broadening) :
    IntegrableOn (fun p => radialInterbandBastinPairDensity band e v m radius p broadening)
      (Set.Icc 0 pMax) := by
  have hpair := stronglyMeasurable_targetCenteredInterbandBastinPairIntegral_radial
    band e v m radius broadening (mass_ne_zero_of_radial_window hradiusPos hradius)
    hradiusPos hbroadening
  have hbound : IntegrableOn
      (fun _ : ℝ => radialInterbandBastinDominatingConstant e v m radius pMax hradius) (Set.Icc 0 pMax) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hbound.mono' (stronglyMeasurable_id.mul
    (Complex.continuous_re.comp_stronglyMeasurable hpair)).aestronglyMeasurable
  exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (fun p hp =>
    norm_radialInterbandBastinPairDensity_le_dominatingConstant
      band e v m radius pMax p broadening hradiusPos hradius hp hbroadening)

/-- Finite radial momentum integral of the interband Bastin-pair density at positive broadening. -/
def finiteRadialInterbandBastinPairIntegral
    (band : TwoBand) (e v m radius pMax broadening : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) (hbroadening : 0 < broadening) : ℝ :=
  have _hi := integrableOn_radialInterbandBastinPairDensity
    band e v m radius pMax broadening hradiusPos hradius hbroadening
  ∫ p in Set.Icc 0 pMax,
    radialInterbandBastinPairDensity band e v m radius p broadening

private theorem continuous_radialCleanInterbandBastinPairLimitDensity
    (band : TwoBand) (e v m : ℝ) (hm : m ≠ 0) :
    Continuous (radialCleanInterbandBastinPairLimitDensity band e v m) := by
  have hE (p : ℝ) := (energy_pos_of_mass_ne_zero v m p 0 hm).ne'
  have hc : Continuous (fun p : ℝ => energy v m p 0) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hasDerivAt_energy_radial v m p (hE p)).continuousAt
  have hBerry : Continuous (fun p : ℝ => berryCurvature band v m p 0) := by
    simp only [berryCurvature, ite_eq_right (hE _)]
    exact continuous_const.div (continuous_const.mul (hc.pow 3))
      (fun p => mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (pow_ne_zero 3 (hE p)))
  exact continuous_id.mul (continuous_const.mul (continuous_const.mul hBerry))

/-- Finite radial momentum integral of the clean interband Bastin-pair limit density. -/
def finiteRadialCleanInterbandBastinPairIntegral
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) : ℝ :=
  have _hi : IntegrableOn (radialCleanInterbandBastinPairLimitDensity band e v m)
      (Set.Icc 0 pMax) :=
    (continuous_radialCleanInterbandBastinPairLimitDensity band e v m hm).integrableOn_Icc
  ∫ p in Set.Icc 0 pMax,
    radialCleanInterbandBastinPairLimitDensity band e v m p

/-- The finite-broadening radial integral converges to the clean local limit integral by
dominated convergence. The bottom filter on strictly positive widths maps to the one-sided
limit `η → 0⁺` by `map_coe_Ioi_atBot`. -/
theorem tendsto_finiteRadialInterbandBastinPairIntegral
    (band : TwoBand) (e v m radius pMax : ℝ)
    (hradiusPos : 0 < radius) (hradius : radius < 2 * |m|) :
    Tendsto
      (fun broadening : Set.Ioi (0 : ℝ) =>
        finiteRadialInterbandBastinPairIntegral
          band e v m radius pMax broadening hradiusPos hradius broadening.property)
      atBot
      (nhds (finiteRadialCleanInterbandBastinPairIntegral band e v m pMax
        (mass_ne_zero_of_radial_window hradiusPos hradius))) := by
  have hi (b : Set.Ioi (0 : ℝ)) := integrableOn_radialInterbandBastinPairDensity
    band e v m radius pMax b hradiusPos hradius b.property
  have _hclean := (continuous_radialCleanInterbandBastinPairLimitDensity band e v m
    (mass_ne_zero_of_radial_window hradiusPos hradius)).integrableOn_Icc
      (a := 0) (b := pMax) (μ := volume)
  unfold finiteRadialInterbandBastinPairIntegral finiteRadialCleanInterbandBastinPairIntegral
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => radialInterbandBastinDominatingConstant e v m radius pMax hradius)
  · exact Eventually.of_forall fun b => (hi b).aestronglyMeasurable
  · exact Eventually.of_forall fun b =>
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc (fun p hp =>
        norm_radialInterbandBastinPairDensity_le_dominatingConstant
          band e v m radius pMax p b hradiusPos hradius hp b.property)
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact ae_of_all _ fun p => (tendsto_comp_coe_Ioi_atBot
      (f := fun b => radialInterbandBastinPairDensity band e v m radius p b)).mpr
        (tendsto_radialInterbandBastinPairDensity band e v m radius p hradiusPos hradius)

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
    (continuousOn_const (c := -(bandSign band * m / 2))).mul hpow
  exact (continuousOn_const (c := -2 * Real.pi * e ^ 2)).mul hBerry

/-- The clean radial momentum integral equals the corresponding positive-energy shell integral.
This is the explicit formal version of `p dp = E dE / v²`. -/
theorem finiteRadialCleanInterbandBastinPairIntegral_eq_energyShell
    (band : TwoBand) (e v m pMax : ℝ) (hm : m ≠ 0) (hpMax : 0 ≤ pMax) :
    finiteRadialCleanInterbandBastinPairIntegral band e v m pMax hm =
      cleanInterbandBastinPairEnergyShellIntegral
        band e m |m| (energy v m pMax 0) (.inl (abs_pos.mpr hm)) (abs_mass_le_energy _ _ _ _) := by
  have hc := continuous_radialCleanInterbandBastinPairLimitDensity band e v m hm
  have _hcc := hc.integrableOn_Icc (a := 0) (b := pMax) (μ := volume)
  have _hoc := hc.integrableOn_Ioc (a := 0) (b := pMax) (μ := volume)
  have _hr : Continuous (fun p : ℝ =>
      cleanInterbandBastinPairRadialEnergyDensity band e m (energy v m p 0) *
        radialEnergyDerivative v m p) := by
    simp_rw [← radialCleanInterbandBastinPairLimitDensity_eq_energyDensity_mul_deriv
      band e v m _ hm]
    exact hc
  have hzero : energy v m 0 0 = |m| := by
    unfold energy energySq
    simp [Real.sqrt_sq_eq_abs]
  have hi : IntervalIntegrable (cleanInterbandBastinPairRadialEnergyDensity band e m)
      volume |m| (energy v m pMax 0) :=
    (intervalIntegrable_radialBerryEnergyDensity band m |m| (energy v m pMax 0)
      (.inl (abs_pos.mpr hm)) (abs_mass_le_energy _ _ _ _)).const_mul (-2 * Real.pi * e ^ 2)
  have _hi0 : IntervalIntegrable (cleanInterbandBastinPairRadialEnergyDensity band e m)
      volume (energy v m 0 0) (energy v m pMax 0) := hzero.symm ▸ hi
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
  simpa only [Function.comp_apply, hzero, cleanInterbandBastinPairEnergyShellIntegral] using hsub

end

end QuantumTheory.Models.MassiveDirac
