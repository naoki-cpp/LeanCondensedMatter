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

theorem tendsto_besselJ_nat (n : ℕ) :
    Tendsto (fun z : ℝ => Complex.besselJ n z) atTop (𝓝 0) := by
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
  induction n using Nat.twoStepInduction with
  | zero => simpa using hc0
  | one => simpa using hc1
  | more n hn hn₁ =>
    have hi : Tendsto (fun z : ℝ => ((z⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have ht := ((hn₁.const_mul (2 * ((n + 1 : ℕ) : ℂ))).mul hi).sub hn
    simp only [mul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have h := besselJ_nat_recurrence n (z : ℂ)
    have hne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    rw [Complex.ofReal_inv, h, mul_comm (z : ℂ), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ring

/-- Each fixed cosine mode decays at infinity. -/
theorem tendsto_polarFourierAngularKernel (n : ℕ) :
    Tendsto (polarFourierAngularKernel n) atTop (𝓝 0) := by
  rw [funext (polarFourierAngularKernel_eq_besselJ n)]
  simpa only [mul_zero] using
    (tendsto_besselJ_nat n).const_mul (((2 * Real.pi : ℝ) : ℂ) * Complex.I ^ n)

/-- A fixed finite set of signed frequencies decays simultaneously. -/
theorem eventually_small_polarFourierAngularKernels (s : Finset ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in atTop, ∀ k ∈ s, ‖polarFourierAngularKernel k.natAbs z‖ < ε := by
  refine (Filter.eventually_all_finset s).2 fun k _ => ?_
  exact (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_polarFourierAngularKernel k.natAbs)).eventually_lt_const hε

/-- Uniform annular cancellation: for every integrable radial harmonic sum and
every observation angle, only the radial absolute mass appears in the bound. The radius threshold
does not depend on the family or its pointwise height. Here the radius is conjugate to momentum
(the physical radius divided by positive ℏ). -/
theorem eventually_norm_shell_harmonic_integral_le
    (s : Finset ℤ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (b θ : ℝ) (c : ℝ → (ℤ →₀ ℂ))
        (density : ℝ → ℝ), a ≤ b → IntervalIntegrable density volume a b →
        IntervalIntegrable (fun p => (p : ℂ) * polarFourierSum s (c p) (p * r) θ) volume a b →
        (∀ p ∈ Set.Ioc a b,
          p * (∑ k ∈ s, ‖c p k‖) ≤ density p) →
        ‖∫ p in a..b, (p : ℂ) * polarFourierSum s (c p) (p * r) θ‖ ≤
          ε * ∫ p in a..b, density p := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (eventually_small_polarFourierAngularKernels s ε hε)
  filter_upwards [eventually_ge_atTop (max 0 (Z / a))] with r hr
  intro b θ c density hab hd _hi hc
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hd.const_mul ε)
  apply Filter.Eventually.of_forall
  intro p hp
  have hz : Z ≤ p * r := calc
    Z ≤ a * r := by
      have h := (div_le_iff₀ ha).1 ((le_max_right 0 (Z / a)).trans hr)
      linarith
    _ ≤ p * r := mul_le_mul_of_nonneg_right hp.1.le ((le_max_left _ _).trans hr)
  have ht : ‖polarFourierSum s (c p) (p * r) θ‖ ≤ ε * (∑ k ∈ s, ‖c p k‖) := by
    unfold polarFourierSum
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul, norm_mul, fourier_two_pi_apply, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_right (hZ (p * r) hz k hk).le (norm_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha.trans hp.1).le]
  exact (mul_le_mul_of_nonneg_left ht (ha.trans hp.1).le).trans
    (by simpa [mul_left_comm] using (mul_le_mul_of_nonneg_left (hc p hp) hε.le))

end
end PolarRadialKernels
