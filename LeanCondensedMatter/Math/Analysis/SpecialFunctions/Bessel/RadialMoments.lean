import LeanCondensedMatter.Math.Analysis.ODE.Radial
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

/-!
# Radial Bessel moments and decay

Finite-interval Bessel-square integrals, radial first-order systems, and the
large-radius decay of the squared J₀/J₁ energy yield the J₁²/r radial moment.
The normalized real-axis Wronskian then reduces the Wronskian-weighted radial
moment to the same integral, with cutoff limit 1/π.

The Bessel differential and recurrence identities come from the hypergeometric series;
the Wronskian condition comes from the analytic Bessel theory. All limits here concern finite interval
integrals, independently of physical momentum normalization or regulators.
-/

namespace BesselRadialMoments

open BesselHypergeometric

noncomputable section

open MeasureTheory
open scoped Interval ComplexConjugate

/-- Exact derivative of the squared Bessel energy on the real axis. -/
private theorem besselEnergy_hasDerivAt (z : ℝ) :
    HasDerivAt (fun r : ℝ =>
      Complex.besselJ 0 (r : ℂ) ^ 2 + Complex.besselJ 1 (r : ℂ) ^ 2)
      (-2 * (Complex.besselJ 1 (z : ℂ) * (Complex.besselJ 0 (z : ℂ) + Complex.besselJ 2 (z : ℂ)) / 2)) z := by
  have h := ((besselJ_zero_hasDerivAt (z : ℂ)).comp_ofReal.pow 2).add
    ((besselJ_one_hasDerivAt (z : ℂ)).comp_ofReal.pow 2)
  convert h using 1
  ring

private theorem intervalIntegrable_besselJ_one_sq_div (a b : ℝ) :
    IntervalIntegrable (fun z : ℝ => Complex.besselJ 1 (z : ℂ) *
      (Complex.besselJ 0 (z : ℂ) + Complex.besselJ 2 (z : ℂ)) / 2) volume a b := by
  have h0 : Continuous (fun z : ℝ => Complex.besselJ 0 (z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z => (besselJ_zero_hasDerivAt (z : ℂ)).comp_ofReal.continuousAt
  have h1 : Continuous (fun z : ℝ => Complex.besselJ 1 (z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z => (besselJ_one_hasDerivAt (z : ℂ)).comp_ofReal.continuousAt
  have h2 : Continuous (fun z : ℝ => Complex.besselJ 2 (z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z => by
      have _hd := ((hasDerivAt_id' (z : ℂ)).div_const (2 : ℂ)).differentiableAt.pow 2
      simpa using (besselJ_nat_hasDerivAt 2 (z : ℂ)).comp_ofReal.continuousAt
  exact ((h1.mul (h0.add h2)).div_const 2).intervalIntegrable a b

/-- Exact finite-interval evaluation of the Bessel-square radial integral.
We integrate the continuous extension of J₁²/r. The recurrence
`besselJ_one_sq_div_eq_half_product` identifies it off the origin. -/
theorem integral_besselJ_one_sq_div (a b : ℝ) :
    (∫ z in a..b, Complex.besselJ 1 (z : ℂ) *
        (Complex.besselJ 0 (z : ℂ) + Complex.besselJ 2 (z : ℂ)) / 2) =
      ((Complex.besselJ 0 (a : ℂ) ^ 2 + Complex.besselJ 1 (a : ℂ) ^ 2) -
        (Complex.besselJ 0 (b : ℂ) ^ 2 + Complex.besselJ 1 (b : ℂ) ^ 2)) / 2 := by
  have hradial := intervalIntegrable_besselJ_one_sq_div a b
  have hint := hradial.const_mul (-2 : ℂ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => besselEnergy_hasDerivAt z) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  linear_combination -hftc / 2

/-- Uniform inverse-radius bound for the two real Bessel harmonics. -/
theorem exists_besselJ_energy_bound :
    ∃ K : ℝ, ∀ r : ℝ, 2 ≤ r → ‖Complex.besselJ 0 (r : ℂ)‖ ^ 2 +
      ‖Complex.besselJ 1 (r : ℂ)‖ ^ 2 ≤ K / r := by
  let X : ℝ → ℝ := fun r => (Complex.besselJ 0 (r : ℂ)).re
  let Y : ℝ → ℝ := fun r => (Complex.besselJ 1 (r : ℂ)).re
  have hXc (r : ℝ) : (X r : ℂ) = Complex.besselJ 0 (r : ℂ) := by
    simpa [X] using besselJ_nat_ofReal_re 0 r
  have hYc (r : ℝ) : (Y r : ℂ) = Complex.besselJ 1 (r : ℂ) := by
    simpa [Y] using besselJ_nat_ofReal_re 1 r
  have hX (r : ℝ) : HasDerivAt X (-Y r) r := by
    have h := (Complex.reCLM.hasFDerivAt.comp r
      (besselJ_zero_hasDerivAt (r : ℂ)).comp_ofReal.hasFDerivAt).hasDerivAt
    convert h using 1 <;> try rfl
    simp [Y]
  have hY (r : ℝ) (hr : r ≠ 0) : HasDerivAt Y (X r - Y r / r) r := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have hrec : 2 * Complex.besselJ 1 (r : ℂ) =
        (r : ℂ) * (Complex.besselJ 0 (r : ℂ) + Complex.besselJ 2 (r : ℂ)) := by
      simpa using besselJ_nat_recurrence 0 (r : ℂ)
    have hcoef : (Complex.besselJ 0 (r : ℂ) - Complex.besselJ 2 (r : ℂ)) / 2 =
        Complex.besselJ 0 (r : ℂ) - Complex.besselJ 1 (r : ℂ) / (r : ℂ) := by
      field_simp [hrc]
      linear_combination hrec
    have hc := (besselJ_one_hasDerivAt (r : ℂ)).comp_ofReal
    rw [hcoef] at hc
    have h := (Complex.reCLM.hasFDerivAt.comp r hc.hasFDerivAt).hasDerivAt
    convert h using 1 <;> try rfl
    have hre : X r - Y r / r =
        (Complex.besselJ 0 (r : ℂ) - Complex.besselJ 1 (r : ℂ) / (r : ℂ)).re := by
      rw [← hXc r, ← hYc r, ← Complex.ofReal_div, ← Complex.ofReal_sub]
      simp
    simpa [Complex.reCLM, ContinuousLinearMap.toSpanSingleton,
      ContinuousLinearMap.compSL] using hre
  obtain ⟨K, hK⟩ := RadialODE.exists_energy_bound_of_firstOrderSystem X Y
    (fun r _ => hX r) (fun r hr => hY r (by linarith))
  refine ⟨K, fun r hr => ?_⟩
  rw [← hXc r, ← hYc r, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  exact hK r hr

/-- The squared sum of the first two Bessel functions decays at infinity
by the radial first-order system and its Lyapunov bound. -/
theorem besselJ_zero_sq_add_one_sq_tendsto_zero :
    Filter.Tendsto (fun r : ℝ =>
      Complex.besselJ 0 (r : ℂ) ^ 2 +
        Complex.besselJ 1 (r : ℂ) ^ 2)
      Filter.atTop (nhds (0 : ℂ)) := by
  obtain ⟨K, hK⟩ := exists_besselJ_energy_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), Filter.eventually_gt_atTop (K / ε)]
    with r hr hrε
  have hr' : 0 < r := by linarith
  rw [dist_zero_right]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_pow, norm_pow]
  exact (hK r hr).trans_lt ((div_lt_iff₀ hr').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hrε))

/-- The large-cutoff limit of the finite-interval first-order Bessel radial
moment is exactly one half. The result is stated as a limit of finite
interval integrals, without conflating it with an unproved Bochner
integrability statement on an infinite set. -/
theorem tendsto_integral_besselJ_one_sq_div :
    Filter.Tendsto (fun R : ℝ =>
      ∫ r in (0 : ℝ)..R, Complex.besselJ 1 (r : ℂ) *
        (Complex.besselJ 0 (r : ℂ) + Complex.besselJ 2 (r : ℂ)) / 2)
      Filter.atTop (nhds (1 / 2 : ℂ)) := by
  have _hint (R : ℝ) := intervalIntegrable_besselJ_one_sq_div 0 R
  have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℂ))
      Filter.atTop (nhds 1) := tendsto_const_nhds
  have hlimit := (hconst.sub besselJ_zero_sq_add_one_sq_tendsto_zero).div_const
    (2 : ℂ)
  convert hlimit using 1
  · funext R
    rw [integral_besselJ_one_sq_div]
    simp [Complex.besselJ_zero]
  · norm_num

/-! ## Wronskian-weighted radial moments -/

private theorem wronskianBesselIntegrand_ae
    (W : ℝ → ℂ) (R : ℝ)
    (hW : ∀ r ∈ Set.uIcc (0 : ℝ) R, r ≠ 0 → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹) :
    (fun r : ℝ => Complex.besselJ 1 (r : ℂ) ^ 2 * W r) =ᵐ[volume.restrict (Set.uIoc 0 R)]
      (fun r : ℝ => ((2 / Real.pi : ℝ) : ℂ) * (Complex.besselJ 1 (r : ℂ) *
        (Complex.besselJ 0 (r : ℂ) + Complex.besselJ 2 (r : ℂ)) / 2)) := by
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0),
    ae_restrict_mem measurableSet_uIoc] with r hr hrange
  rw [hW r (Set.uIoc_subset_uIcc hrange) hr, ← besselJ_one_sq_div_eq_half_product r hr]
  ring

/-- The weighted moment is integrable because it agrees almost everywhere
with a continuous product of first-kind Bessel functions. -/
theorem intervalIntegrable_wronskianBesselIntegrand
    (W : ℝ → ℂ) (R : ℝ)
    (hW : ∀ r ∈ Set.uIcc (0 : ℝ) R, r ≠ 0 → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹) :
    IntervalIntegrable (fun r : ℝ => Complex.besselJ 1 (r : ℂ) ^ 2 * W r) volume 0 R :=
  ((intervalIntegrable_besselJ_one_sq_div 0 R).const_mul ((2 / Real.pi : ℝ) : ℂ)).congr_ae
    (wronskianBesselIntegrand_ae W R hW).symm

/-- Only the weight on the punctured integration interval matters since J₁ vanishes at zero. -/
private theorem integral_wronskianBesselIntegrand_eq_const_mul
    (W : ℝ → ℂ) (R : ℝ)
    (hW : ∀ r ∈ Set.uIcc (0 : ℝ) R, r ≠ 0 → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹) :
    (∫ r in (0 : ℝ)..R, Complex.besselJ 1 (r : ℂ) ^ 2 * W r) =
      (((2 / Real.pi : ℝ) : ℂ)) * ∫ r in (0 : ℝ)..R, Complex.besselJ 1 (r : ℂ) *
        (Complex.besselJ 0 (r : ℂ) + Complex.besselJ 2 (r : ℂ)) / 2 := by
  have _hweighted := intervalIntegrable_wronskianBesselIntegrand W R hW
  have hradial := intervalIntegrable_besselJ_one_sq_div 0 R
  have _hscaled := hradial.const_mul ((2 / Real.pi : ℝ) : ℂ)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae_restrict (wronskianBesselIntegrand_ae W R hW)

/-- Endpoint formula for the normalized Wronskian weight on an oriented interval. -/
theorem integral_wronskianBesselIntegrand_eq_endpoints
    (W : ℝ → ℂ) (R : ℝ)
    (hW : ∀ r ∈ Set.uIcc (0 : ℝ) R, r ≠ 0 → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹) :
    (∫ r in (0 : ℝ)..R, Complex.besselJ 1 (r : ℂ) ^ 2 * W r) =
      (((2 / Real.pi : ℝ) : ℂ)) *
        ((1 - (Complex.besselJ 0 (R : ℂ) ^ 2 +
            Complex.besselJ 1 (R : ℂ) ^ 2)) / 2) := by
  have _hweighted := intervalIntegrable_wronskianBesselIntegrand W R hW
  have _hradial := intervalIntegrable_besselJ_one_sq_div 0 R
  rw [integral_wronskianBesselIntegrand_eq_const_mul W R hW, integral_besselJ_one_sq_div]
  simp [Complex.besselJ_zero]

/-- The cutoff limit requires the normalized Wronskian only at positive radii. -/
theorem tendsto_integral_wronskianBesselIntegrand_one_div_pi
    (W : ℝ → ℂ) (hW : ∀ r : ℝ, 0 < r → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹) :
    Filter.Tendsto
      (fun R : ℝ => ∫ r in (0 : ℝ)..R, Complex.besselJ 1 (r : ℂ) ^ 2 * W r)
      Filter.atTop (nhds (((1 / Real.pi : ℝ) : ℂ))) := by
  have hwindow (R : ℝ) (hR : 0 ≤ R) :
      ∀ r ∈ Set.uIcc (0 : ℝ) R, r ≠ 0 → W r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹ := by
    rw [Set.uIcc_of_le hR]
    exact fun r hr hne => hW r (lt_of_le_of_ne hr.1 (Ne.symm hne))
  have _hweighted (R : ℝ) (hR : 0 ≤ R) :=
    intervalIntegrable_wronskianBesselIntegrand W R (hwindow R hR)
  have _hradial (R : ℝ) := intervalIntegrable_besselJ_one_sq_div 0 R
  have h := tendsto_integral_besselJ_one_sq_div.const_mul ((2 / Real.pi : ℝ) : ℂ)
  rw [show ((2 / Real.pi : ℝ) : ℂ) * (1 / 2 : ℂ) = ((1 / Real.pi : ℝ) : ℂ) by
    push_cast
    ring] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (integral_wronskianBesselIntegrand_eq_const_mul W R (hwindow R hR)).symm

end

end BesselRadialMoments
