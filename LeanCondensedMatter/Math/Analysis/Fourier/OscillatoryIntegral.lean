import LeanCondensedMatter.Math.Analysis.Fourier.Plancherel
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-! # Finite-time oscillatory integral and approximate identity

The integral of exp(iωs) on [0,t], including resonance and its squared norm.
The exact finite-time integral is independent of any physical model. Its normalized
squared-norm profile and long-time approximate identity are developed below.
-/
namespace OscillatoryIntegral
noncomputable section
open MeasureTheory

/-- The finite-time phase integral, defined also at zero frequency. -/
def timeIntegral (frequency time : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..time, Complex.exp (Complex.I * ((frequency * s : ℝ) : ℂ))

/-- Exact nonresonant phase integral. -/
theorem timeIntegral_of_ne_zero (frequency time : ℝ) (hfrequency : frequency ≠ 0) :
    timeIntegral frequency time =
      (Complex.exp (Complex.I * ((frequency * time : ℝ) : ℂ)) - 1) /
        (Complex.I * (frequency : ℂ)) := by
  have hc : Complex.I * (frequency : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hfrequency)
  simpa [timeIntegral, Complex.ofReal_mul, mul_assoc, hc] using
    integral_exp_mul_complex_zero_left (Complex.I * (frequency : ℂ)) time

/-- The resonant phase integral is the elapsed time. -/
theorem timeIntegral_zero (time : ℝ) : timeIntegral 0 time = (time : ℂ) := by
  simp [timeIntegral]

/-- The finite-time sinc kernel is regular at resonance, including zero elapsed time. -/
theorem norm_timeIntegral_sq (frequency time : ℝ) :
    ‖timeIntegral frequency time‖ ^ 2 = time ^ 2 * Real.sinc (frequency * time / 2) ^ 2 := by
  by_cases hfrequency : frequency = 0
  · simp [hfrequency, timeIntegral_zero]
  have hs (x : ℝ) : x * Real.sinc x = Real.sin x := by
    simpa [Real.sinc_eq_dslope] using sub_smul_dslope Real.sin 0 x
  rw [timeIntegral_of_ne_zero frequency time hfrequency]
  simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  rw [← hs]
  field_simp

end
end OscillatoryIntegral

/-! # An approximate-identity bridge for the finite-time oscillatory kernel

The unit-time energy profile is the squared norm of the actual phase integral,
with the standard 2π normalization. Its decay at infinity is derived from
the nonresonant sine formula; Mathlib's general peak-function theorem then
supplies its scaled limit using Plancherel normalization.
-/

namespace OscillatoryIntegral
noncomputable section
open Filter MeasureTheory Bornology
open scoped Topology

/-- The nonnegative unit-time spectral profile. -/
def spectralProfile (frequency : ℝ) : ℝ :=
  ‖timeIntegral frequency 1‖ ^ 2 / (2 * Real.pi)

theorem spectralProfile_nonneg (frequency : ℝ) :
    0 ≤ spectralProfile frequency := by
  unfold spectralProfile
  positivity

/-- The unit-time spectral profile decays fast enough for the peak-function theorem.
The estimate uses the nonresonant sine formula; no Fourier transform is needed. -/
theorem spectralProfile_decay :
    Tendsto (fun frequency : ℝ => ‖frequency‖ * spectralProfile frequency)
      (cobounded ℝ) (𝓝 0) := by
  have _hne : ∀ᶠ x : ℝ in cobounded ℝ, x ≠ 0 := eventually_ne_cobounded 0
  have _habs : ∀ᶠ x : ℝ in cobounded ℝ, |x| ≠ 0 :=
    _hne.mono fun _ hx => abs_ne_zero.mpr hx
  have hbound : ∀ᶠ x : ℝ in cobounded ℝ,
      ‖x‖ * spectralProfile x ≤ (2 / Real.pi) * ‖x⁻¹‖ := by
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℝ)).eventually (eventually_gt_atTop 0)]
      with x hn
    have hx := norm_pos_iff.mp hn
    rw [spectralProfile, norm_timeIntegral_sq, mul_one,
      Real.sinc_of_ne_zero (div_ne_zero hx two_ne_zero), div_pow, div_pow, norm_inv,
      ← sq_abs x, ← Real.norm_eq_abs]
    field_simp
    linarith [Real.sin_sq_le_one (x / 2)]
  have hinv : Tendsto (fun x : ℝ => ‖x⁻¹‖) (cobounded ℝ) (𝓝 0) := by
    simpa only [norm_zero] using (Filter.tendsto_inv₀_cobounded (α := ℝ)).norm
  exact squeeze_zero'
    (Eventually.of_forall fun x => mul_nonneg (norm_nonneg x) (spectralProfile_nonneg x))
    hbound (by simpa only [mul_zero] using hinv.const_mul (2 / Real.pi))

open FourierTransform in
/-- Plancherel for the unit time window gives unit mass in angular frequency. -/
theorem integral_spectralProfile : (∫ ω : ℝ, spectralProfile ω) = 1 := by
  let S := Set.Ioc (0 : ℝ) 1
  let f := S.indicator (fun _ => (1 : ℂ))
  have hS : MeasurableSet S := measurableSet_Ioc
  have hfin : volume S ≠ ⊤ := by simp [S, Real.volume_Ioc]
  have h₁ : Integrable f := (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have h₂ : MemLp f 2 := memLp_indicator_const 2 hS.nullMeasurableSet 1 (.inr hfin)
  have _hphase (w : ℝ) : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • f v) := by
    simp only [smul_eq_mul]
    apply h₁.bdd_mul (c := 1)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Eventually.of_forall fun v => (Complex.norm_exp_ofReal_mul_I _).le
  have _hwin (w : ℝ) : IntegrableOn
      (fun v : ℝ => Complex.exp (Complex.I * ↑(w * v))) S :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have _hind (w : ℝ) := (integrable_indicator_iff hS).2 (_hwin w)
  have hF (w : ℝ) : 𝓕 f w = timeIntegral (-2 * Real.pi * w) 1 := by
    rw [Real.fourier_real_eq_integral_exp_smul, timeIntegral,
      intervalIntegral.integral_of_le zero_le_one, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp only [f, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1
      push_cast
      ring
    · simp [f, Set.indicator_of_notMem hx]
  have _hf := h₂.norm.integrable_sq
  have hFourier : MemLp (𝓕 f) 2 :=
    (memLp_congr_ae (FourierPlancherel.fourier_ae_eq_L2 f h₁ h₂)).mpr (Lp.memLp _)
  have hscaled : Integrable (fun w => ‖timeIntegral (-2 * Real.pi * w) 1‖ ^ 2) := by
    simpa only [hF] using hFourier.norm.integrable_sq
  have htime := (integrable_comp_mul_left_iff (fun ω => ‖timeIntegral ω 1‖ ^ 2)
    (show -2 * Real.pi ≠ 0 by positivity)).mp hscaled
  have _hprofile : Integrable spectralProfile := htime.div_const (2 * Real.pi)
  have _hS : Integrable (S.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have hnorm : (∫ x, ‖f x‖ ^ 2) = 1 := by
    have he : (fun x => ‖f x‖ ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ S <;> simp [f, hx]
    rw [he, integral_indicator hS, setIntegral_const]
    simp [S, Real.volume_real_Ioc]
  have h := FourierPlancherel.integral_norm_fourier_sq f h₁ h₂
  simp_rw [hF, hnorm] at h
  rw [Measure.integral_comp_mul_left (fun ω => ‖timeIntegral ω 1‖ ^ 2),
    abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at h
  unfold spectralProfile
  rw [integral_div, div_eq_inv_mul]
  exact h

/-- The scaled unit-time profile recovers an integrable density at resonance. -/
theorem tendsto_scaled_spectralProfile
    (density : ℝ → ℝ) (hDensity : Integrable density)
    (hContinuous : ContinuousAt density 0) :
    Tendsto
      (fun time : ℝ => ∫ energy : ℝ,
        (time * spectralProfile (time * energy)) * density energy)
      atTop (𝓝 (density 0)) := by
  have hprofile : Continuous spectralProfile := by
    have htime : Continuous (fun x : ℝ => ‖timeIntegral x 1‖ ^ 2) := by
      simp only [norm_timeIntegral_sq]
      exact continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow 2)
    exact htime.div_const (2 * Real.pi)
  have hscaled (t : ℝ) : Integrable
      (fun x : ℝ => t * spectralProfile (t * x) * density x) := by
    have hcont : Continuous (fun x : ℝ => t * spectralProfile (t * x)) :=
      (hprofile.comp (continuous_id.const_mul t)).const_mul t
    apply hDensity.bdd_mul (c := ‖t‖ * (1 / (2 * Real.pi))) hcont.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (spectralProfile _), abs_of_nonneg (spectralProfile_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [spectralProfile, norm_timeIntegral_sq, one_pow, mul_one, one_mul]
    exact div_le_div_of_nonneg_right
      ((sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _)) (by positivity)
  have _hsmul (t : ℝ) : Integrable (fun x : ℝ =>
      (t ^ Module.finrank ℝ ℝ * spectralProfile (t • x)) • density x) := by
    simpa only [Module.finrank_self, pow_one, smul_eq_mul] using hscaled t
  have h := tendsto_integral_comp_smul_smul_of_integrable
    (φ := spectralProfile) spectralProfile_nonneg integral_spectralProfile
    (by simpa using spectralProfile_decay) hDensity hContinuous
  simpa only [Module.finrank_self, pow_one, smul_eq_mul] using h

end
end OscillatoryIntegral
