import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Large-momentum estimates for the quadratic radial resolvent

Quadratic dominance gives a vanishing boundary term and an integrable remainder
after integration by parts.
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels

private theorem half_sq_le_norm
    (v p : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hp : max (1 : ℝ)
        (2 * ‖center‖ / v ^ 2) ≤ p) :
    v ^ 2 * p ^ 2 / 2 ≤ ‖center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖ := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
  have hpA : 2 * ‖center‖ / v ^ 2 ≤ p :=
    (le_max_right _ _).trans hp
  have hAp : 2 * ‖center‖ ≤ v ^ 2 * p := by
    have h := (div_le_iff₀ hv2).mp hpA
    nlinarith
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hAp2 : 2 * ‖center‖ ≤ v ^ 2 * p ^ 2 := by
    have hmul := mul_nonneg hv2.le (sub_nonneg.mpr hp2)
    nlinarith
  have hquad : 0 ≤ v ^ 2 * p ^ 2 := mul_nonneg (sq_nonneg v) (sq_nonneg p)
  have hnorm :
      ‖(((v ^ 2 * p ^ 2 : ℝ) : ℂ))‖ = v ^ 2 * p ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hquad]
  have hdiff :
      (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) -
        center =
        -(((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by
    ring
  have htri :=
    norm_sub_le (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) center
  rw [hdiff, norm_neg, hnorm] at htri
  linarith

private theorem denominator_ne_of_large (v p : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hp : max (1 : ℝ) (2 * ‖center‖ / v ^ 2) ≤ p) :
    center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
  have hpos : 0 < p := zero_lt_one.trans_le ((le_max_left _ _).trans hp)
  exact norm_pos_iff.mp ((show 0 < v ^ 2 * p ^ 2 / 2 by positivity).trans_le
    (half_sq_le_norm v p center hv hp))

/-- The reciprocal quadratic resolvent norm is bounded by the
inverse half-dispersion beyond the center-dependent UV threshold. -/
theorem norm_inv_le_inv_half_sq
    (v p : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hp : max (1 : ℝ) (2 * ‖center‖ / v ^ 2) ≤ p) :
    ‖(center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹‖ ≤
      (v ^ 2 * p ^ 2 / 2)⁻¹ := by
  have hn := denominator_ne_of_large v p center hv hp
  have hpos : 0 < p := zero_lt_one.trans_le ((le_max_left _ _).trans hp)
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr hn) (by positivity)]
  exact half_sq_le_norm v p center hv hp

/-- The ultraviolet boundary term in the radial Fourier integration-by-parts
identity vanishes for a quadratic spectral-center denominator with nonzero
velocity. The proof uses only the explicit quadratic resolvent bound and
the uniform `2π` bound on the first angular harmonic, not Bessel asymptotics. -/
theorem tendsto_firstHarmonicBoundary_zero
    (v c : ℝ) (center : ℂ) (hv : v ≠ 0) :
    (∀ᶠ p : ℝ in Filter.atTop, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) ∧
    Filter.Tendsto
      (fun p : ℝ => (p : ℂ) *
        polarFourierAngularKernel 1 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop (nhds 0) := by
  let cutoff : ℝ := max 1 (2 * ‖center‖ / v ^ 2)
  have hden : ∀ᶠ p : ℝ in Filter.atTop, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    (Filter.eventually_ge_atTop cutoff).mono fun p hp => denominator_ne_of_large v p center hv hp
  refine ⟨hden, ?_⟩
  let coeff : ℝ := 4 * Real.pi / v ^ 2
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hpoint (p : ℝ) (hp : cutoff ≤ p) (hp0 : 0 < p) :
      ‖(p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ ≤
        coeff / p := by
    have _hne := denominator_ne_of_large v p center hv hp
    have hK := (polarFourierAngularKernel_norm_le 1) (p * c)
    have hD := norm_inv_le_inv_half_sq
      v p (center) hv hp
    calc
      ‖(p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ =
          p * ‖polarFourierAngularKernel 1 (p * c)‖ *
            ‖((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
      _ ≤ p * (2 * Real.pi) *
            ‖((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hK hp0.le
      _ ≤ p * (2 * Real.pi) * (v ^ 2 * p ^ 2 / 2)⁻¹ := by
        exact mul_le_mul_of_nonneg_left hD
          (mul_nonneg hp0.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le))
      _ = coeff / p := by
        dsimp [coeff]
        field_simp [ne_of_gt hp0, pow_ne_zero 2 hv]
        ring
  have hlimit : Filter.Tendsto (fun p : ℝ => coeff / p)
      Filter.atTop (nhds 0) := by
    simpa only [id_eq] using
      (Filter.tendsto_id : Filter.Tendsto (fun p : ℝ => p)
        Filter.atTop Filter.atTop).const_div_atTop coeff
  have hnorm : Filter.Tendsto
      (fun p : ℝ => ‖(p : ℂ) *
        polarFourierAngularKernel 1 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · exact hden.mono fun p _ => norm_nonneg _
    · refine (Filter.eventually_ge_atTop cutoff).mono fun p hp => ?_
      exact hpoint p hp (zero_lt_one.trans_le ((le_max_left _ _).trans hp))
    · exact hlimit
  exact (tendsto_zero_iff_norm_tendsto_zero).2 hnorm

open MeasureTheory

private theorem remainder_majorant_eq (v p : ℝ) (hv : v ≠ 0) (hp : 0 < p) :
    (p * (2 * Real.pi)) * (2 * v ^ 2 * p) * ((v ^ 2 * p ^ 2 / 2)⁻¹) ^ 2 =
      (16 * Real.pi / v ^ 2) * p ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hp.le, Real.rpow_two]
  field_simp [hp.ne', pow_ne_zero 2 hv]
  ring

/-- The differentiated resolvent remainder is at most
`16π/(v²p²)` beyond the explicit quadratic-dominance threshold. -/
theorem norm_fourierRemainder_le
    (v c p : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hp : max (1 : ℝ)
        (2 * ‖center‖ / v ^ 2) ≤ p) :
    ‖(p : ℂ) * polarFourierAngularKernel 1 (p * c) *
        ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)‖ ≤
      (16 * Real.pi / v ^ 2) * p ^ (-2 : ℝ) := by
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := by linarith
  have _hne := denominator_ne_of_large v p center hv hp
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hK := (polarFourierAngularKernel_norm_le 1) (p * c)
  have hD := norm_inv_le_inv_half_sq
    v p (center) hv hp
  have hnorm :
      ‖(p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2)‖ =
      (p * ‖polarFourierAngularKernel 1 (p * c)‖) *
        (2 * v ^ 2 * p) *
        ‖((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ ^ 2 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp0, Complex.norm_two]
    rw [sq_abs, ← mul_assoc]
  rw [hnorm]
  calc
    (p * ‖polarFourierAngularKernel 1 (p * c)‖) *
        (2 * v ^ 2 * p) *
        ‖((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹‖ ^ 2 ≤
      (p * (2 * Real.pi)) * (2 * v ^ 2 * p) *
        ((v ^ 2 * p ^ 2 / 2)⁻¹) ^ 2 := by
      gcongr
    _ = (16 * Real.pi / v ^ 2) * p ^ (-2 : ℝ) := remainder_majorant_eq v p hv hp0

/-- Integrability on any ultraviolet half-line beyond the explicit
quadratic-dominance threshold. The denominator is separated from zero there. -/
theorem integrableOn_fourierRemainder
    (v c a : ℝ) (center : ℂ) (hv : v ≠ 0)
    (ha : max (1 : ℝ)
        (2 * ‖center‖ / v ^ 2) ≤ a) :
    IntegrableOn
      (fun p : ℝ =>
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹ ^ 2))
      (Set.Ioi a) := by
  have hne (p : ℝ) (hp : p ∈ Set.Ioi a) :=
    denominator_ne_of_large v p center hv (ha.trans hp.le)
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha0 : 0 < a := by linarith
  have hpow : IntegrableOn (fun p : ℝ => p ^ (-2 : ℝ)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha0
  have hmajor :
      IntegrableOn (fun p : ℝ =>
        (16 * Real.pi / v ^ 2) * p ^ (-2 : ℝ)) (Set.Ioi a) :=
    hpow.const_mul _
  have hK : Continuous (fun p : ℝ => polarFourierAngularKernel 1 (p * c)) :=
    (continuous_polarFourierAngularKernel 1).comp (continuous_id.mul continuous_const)
  have hd : Continuous (fun p : ℝ => center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  apply hmajor.mono'
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Complex.continuous_ofReal.mul hK).continuousOn.mul
      ((continuous_const.mul Complex.continuous_ofReal).continuousOn.mul
        ((hd.continuousOn.inv₀ hne).pow 2))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  exact norm_fourierRemainder_le v c p center hv
    (ha.trans hp.le)

end

end RadialResolvent
