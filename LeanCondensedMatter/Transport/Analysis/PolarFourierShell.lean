import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.ShellDecay
import LeanCondensedMatter.Transport.Analysis.PolarFourier

set_option linter.style.header false

/-!
# Cancellation on a physical momentum annulus

This optional extension of the polar inverse Fourier transform uses decay of the Fourier–Bessel
harmonics away from zero momentum. The radius is physical displacement, not its conjugate divided by ℏ.
-/

namespace QuantumTheory.Transport
open MeasureTheory PolarRadialKernels AngularHarmonics
noncomputable section


/-- Angular cancellation bounds a normalized annular Fourier transform by any
positive fraction of the integrated radial envelope, once the observation
radius is sufficiently large. The threshold is independent of field and
observation angle, including families concentrated at a moving momentum. -/
theorem eventually_norm_polarInverseFourier_annulus_le
    (s : Finset ℤ) (a ℏ ε : ℝ) [NeZero ℏ] (ha : 0 < a) (hh : 0 < ℏ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ (P θ : ℝ) (f : ℝ → ℝ → ℂ) (d : ℝ → ℝ),
      a ≤ P → Continuous (Function.uncurry f) →
      (∃ c : ℝ → (ℤ →₀ ℂ), ∀ p t, f p t = (c p).fourierSum s t) →
      IntervalIntegrable (fun p => p * d p) volume a P →
      (∀ p ∈ Set.Ioc a P, ∀ t, ‖f p t‖ ≤ d p) →
      ‖finiteCutoffMomentumPolarInverseFourier ℏ P f (polarPoint2D R θ) -
        finiteCutoffMomentumPolarInverseFourier ℏ a f (polarPoint2D R θ)‖ ≤
      momentumMeasurePrefactor ℏ * (ε * ∫ p in a..P, p * d p) := by
  let N := max 1 (s.card : ℝ)
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1
    (eventually_norm_shell_harmonic_integral_le s ha (div_pos hε hN))
  filter_upwards [Filter.eventually_ge_atTop (Z * ℏ)] with R hR
  intro P θ f d hP hf hr hd hen
  obtain ⟨c, hc⟩ := hr
  let g (p t : ℝ) := (((p : ℂ) * polarFourierRadialPhase (p * R / ℏ) (t - θ)) * f p t)
  have hg : Continuous (Function.uncurry g) := by
    change Continuous fun x : ℝ × ℝ => ((x.1 : ℂ) * polarFourierRadialPhase (x.1 * R / ℏ) (x.2 - θ)) * f x.1 x.2
    apply Continuous.mul _ hf
    unfold polarFourierRadialPhase
    fun_prop
  let inner (p : ℝ) := (p : ℂ) * polarFourierSum s (c p) (p * (R/ℏ)) θ
  have he (p : ℝ) : (∫ t in (0 : ℝ)..(2 * Real.pi), g p t) = inner p := by
    dsimp only [g, inner]
    simp only [hc, ← mul_div_assoc p R ℏ, mul_assoc, intervalIntegral.integral_const_mul,
      integral_polarFourierRadialPhase_fourierSum]
  have hi : Continuous inner := by
    rw [← funext he]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * Real.pi)
  have hfP (b : ℝ) : finiteCutoffMomentumPolarInverseFourier ℏ b f (polarPoint2D R θ) =
      (momentumMeasurePrefactor ℏ : ℂ) * ∫ p in (0 : ℝ)..b, inner p := by
    rw [show f = (fun p t => (c p).fourierSum s t) from funext (fun p => funext (hc p))]
    rw [finiteCutoffMomentumPolarInverseFourier_polarPoint2D_harmonics_extended]
    simpa only [inner, mul_div_assoc] using
      congrArg ((momentumMeasurePrefactor ℏ : ℂ) * ·)
        (polarIntegral_eq_integral (hi.intervalIntegrable (μ := volume) 0 b))
  have h₀ := hZ (R/ℏ) ((le_div_iff₀ hh).2 hR) P θ c (fun p => N * (p * d p)) hP
    (hd.const_mul N) (hi.intervalIntegrable a P) (by
      intro p hp
      have hb (t : ℝ) : ‖(c p).fourierSum s t‖ ≤ d p := hc p t ▸ hen p hp t
      rw [mul_left_comm N]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le_of_fourierSum (c p) s hb).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ((norm_nonneg _).trans (hb 0))))
        (ha.trans hp.1).le)
  have hμ := (momentumMeasurePrefactor_pos ℏ hh.ne').le
  rw [hfP, hfP, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable 0 P)
      (hi.intervalIntegrable 0 a),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
  apply mul_le_mul_of_nonneg_left _ hμ
  apply h₀.trans_eq
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, div_mul_cancel₀ _ hN.ne']


end
end QuantumTheory.Transport
