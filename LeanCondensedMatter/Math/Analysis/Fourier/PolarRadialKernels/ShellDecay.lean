import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.RadialMoments

set_option linter.style.header false

/-!
# Decay of Fourier–Bessel harmonics on a momentum shell

Keeping the momentum away from zero makes angular cancellation uniform in the observation angle
and in the choice of radial coefficients with bounded total absolute mass. No pointwise bound on
a narrowing radial peak is needed. The interval excludes the origin; zero-momentum and off-shell
contributions must be estimated separately.
-/

namespace PolarRadialKernels
open AngularHarmonics BesselHypergeometric Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem tendsto_besselJ_low :
    ∀ n : Fin 3, Tendsto (fun z : ℝ => Complex.besselJ (n : ℕ) z) atTop (𝓝 0) := by
  let J (n : ℕ) (z : ℝ) := (Complex.besselJ n z).re
  have hc (n : ℕ) (z : ℝ) : (J n z : ℂ) = Complex.besselJ n z := besselJ_nat_ofReal_re n z
  have hreal0 (z : ℝ) : (J 0 z : ℂ) = Complex.besselJ 0 z := by simpa using hc 0 z
  have hreal1 (z : ℝ) : (J 1 z : ℂ) = Complex.besselJ 1 z := by simpa using hc 1 z
  have he : Tendsto (fun z : ℝ => J 0 z ^ 2 + J 1 z ^ 2) atTop (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      BesselRadialMoments.besselJ_zero_sq_add_one_sq_tendsto_zero
    change Tendsto (fun z : ℝ => (Complex.besselJ 0 z ^ 2 + Complex.besselJ 1 z ^ 2).re) _ _ at h
    simpa only [← hreal0, ← hreal1, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.ofReal_re, Complex.zero_re] using h
  have h0 : Tendsto (J 0) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have h := (squeeze_zero (fun z => sq_nonneg (J 0 z)) (fun z => le_add_of_nonneg_right (sq_nonneg (J 1 z))) he).sqrt
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have h1 : Tendsto (J 1) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have h := (squeeze_zero (fun z => sq_nonneg (J 1 z)) (fun z => le_add_of_nonneg_left (sq_nonneg (J 0 z))) he).sqrt
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hc0 : Tendsto (fun z : ℝ => Complex.besselJ 0 z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hreal0, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h0
  have hc1 : Tendsto (fun z : ℝ => Complex.besselJ 1 z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hreal1, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h1
  intro n
  fin_cases n
  · exact hc0
  · exact hc1
  · have hi : Tendsto (fun z : ℝ => ((z⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have ht := ((hc1.const_mul 2).mul hi).sub hc0
    apply (show Tendsto (fun z : ℝ => 2 * Complex.besselJ 1 z * ((z⁻¹ : ℝ) : ℂ) -
      Complex.besselJ 0 z) atTop (𝓝 0) by simpa using ht).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have h := besselJ_nat_recurrence 0 (z : ℂ)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add] at h
    have hn : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    push_cast
    field_simp
    linear_combination h

/-- All three Fourier kernels of a polar in-plane Pauli sandwich become small at once,
with no positive disorder width or ultraviolet assumption. -/
theorem eventually_small_polarFourierAngularKernels (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in atTop, ‖polarFourierZerothAngularKernel z‖ < ε ∧
      ‖polarFourierFirstCosineAngularKernel z‖ < ε ∧ ‖polarFourierSecondCosineAngularKernel z‖ < ε := by
  have h0 := (tendsto_besselJ_low 0).const_mul ((2 * Real.pi : ℝ) : ℂ)
  have h1 := (tendsto_besselJ_low 1).const_mul (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  have h2 := ((tendsto_besselJ_low 2).const_mul ((2 * Real.pi : ℝ) : ℂ)).neg
  have hK0 : Tendsto polarFourierZerothAngularKernel atTop (𝓝 0) := by
    rw [funext polarFourierZerothAngularKernel_eq_besselJ]
    simpa using h0
  have hK1 : Tendsto polarFourierFirstCosineAngularKernel atTop (𝓝 0) := by
    rw [funext polarFourierFirstCosineAngularKernel_eq_besselJ]
    simpa using h1
  have hK2 : Tendsto polarFourierSecondCosineAngularKernel atTop (𝓝 0) := by
    rw [funext polarFourierSecondCosineAngularKernel_eq_besselJ]
    simpa using h2
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hK0).eventually_lt_const hε,
    (tendsto_zero_iff_norm_tendsto_zero.mp hK1).eventually_lt_const hε,
    (tendsto_zero_iff_norm_tendsto_zero.mp hK2).eventually_lt_const hε] with z h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Uniform annular cancellation: for every allowed family of radial harmonic coefficients and
every observation angle, only the radial absolute mass appears in the bound. The radius threshold
does not depend on the family or its pointwise height. Here the radius is conjugate to momentum
(the physical radius divided by positive ℏ). -/
theorem eventually_norm_shell_harmonic_integral_le
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (b θ : ℝ) (c : ℝ → AngularHarmonicCoefficients ℂ)
        (density : ℝ → ℝ), a ≤ b → IntervalIntegrable density volume a b →
        (∀ p ∈ Set.Ioc a b,
          p * (‖(c p).constant‖ + ‖(c p).firstCosine‖ + ‖(c p).firstSine‖ +
            2 * ‖(c p).secondCosine‖ + ‖(c p).secondMixed‖) ≤ density p) →
        ‖∫ p in a..b, (p : ℂ) * polarFourierHarmonicKernel (c p) (p * r) θ‖ ≤
          ε * ∫ p in a..b, density p := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (eventually_small_polarFourierAngularKernels ε hε)
  filter_upwards [eventually_ge_atTop (max 0 (Z / a))] with r hr
  intro b θ c density hab hd hc
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hd.const_mul ε)
  apply Filter.Eventually.of_forall
  intro p hp
  have hz : Z ≤ p * r := calc
    Z ≤ a * r := by
      have h := (div_le_iff₀ ha).1 ((le_max_right 0 (Z / a)).trans hr)
      linarith
    _ ≤ p * r := mul_le_mul_of_nonneg_right hp.1.le ((le_max_left _ _).trans hr)
  obtain ⟨K0, K1, K2⟩ := hZ (p * r) hz
  have hco : ‖((Real.cos θ : ℝ) : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one θ
  have hsi : ‖((Real.sin θ : ℝ) : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one θ
  have cs : ‖((Real.cos θ : ℝ) : ℂ) ^ 2 - ((Real.sin θ : ℝ) : ℂ) ^ 2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    linarith [pow_le_one₀ (n := 2) (norm_nonneg _) hco, pow_le_one₀ (n := 2) (norm_nonneg _) hsi]
  have ht : ‖polarFourierHarmonicKernel (c p) (p * r) θ‖ ≤
      ε * (‖(c p).constant‖ + ‖(c p).firstCosine‖ + ‖(c p).firstSine‖ +
        2 * ‖(c p).secondCosine‖ + ‖(c p).secondMixed‖) := by
    unfold polarFourierHarmonicKernel
    calc
      _ ≤ (‖polarFourierZerothAngularKernel (p * r)‖ * ‖(c p).constant‖ +
        ‖polarFourierFirstCosineAngularKernel (p * r)‖ *
          (‖((Real.cos θ : ℝ) : ℂ)‖ * ‖(c p).firstCosine‖ +
           ‖((Real.sin θ : ℝ) : ℂ)‖ * ‖(c p).firstSine‖)) +
        ‖polarFourierSecondCosineAngularKernel (p * r)‖ *
          (‖((Real.cos θ : ℝ) : ℂ) ^ 2 - ((Real.sin θ : ℝ) : ℂ) ^ 2‖ * ‖(c p).secondCosine‖ +
            (‖((Real.cos θ : ℝ) : ℂ)‖ * ‖((Real.sin θ : ℝ) : ℂ)‖) * ‖(c p).secondMixed‖) := by
          apply (norm_add_le _ _).trans
          apply add_le_add
          · apply (norm_add_le _ _).trans
            simp only [norm_mul]
            gcongr
            exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
          · simp only [norm_mul]
            gcongr
            exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ (ε * ‖(c p).constant‖ + ε * (1 * ‖(c p).firstCosine‖ + 1 * ‖(c p).firstSine‖)) +
          ε * (2 * ‖(c p).secondCosine‖ + (1 * 1) * ‖(c p).secondMixed‖) := by gcongr
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.trans hp.1).le]
  exact (mul_le_mul_of_nonneg_left ht (ha.trans hp.1).le).trans
    (by simpa [mul_left_comm] using (mul_le_mul_of_nonneg_left (hc p hp) hε.le))

end
end PolarRadialKernels
