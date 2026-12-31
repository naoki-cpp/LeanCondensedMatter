import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import Mathlib.Analysis.Complex.Norm

set_option linter.style.header false

/-!
# Single and paired resolvents near a moving radial shell

A uniform mass bound for a disorder-weighted resolvent pair implies that the single
resolvent's radial absolute integral is little-o of the inverse square root of disorder.
The auxiliary Lorentzian width is chosen independently of the complex spectral center.
-/

namespace Lorentzian
open Filter MeasureTheory
open scoped Interval

/-- A single resolvent can be controlled by the normalized two-propagator shell and an
auxiliary Lorentzian. The auxiliary width is free and independent of the physical width.
This avoids any domination assumption at a moving pole. -/
private theorem sqrt_div_le_smoothed_shell
    (w t δ x d : ℝ) (hw : 0 ≤ w) (ht : 0 < t) (hδ : 0 < δ) (hd : 0 < d)
    (hx : |x| ≤ d) :
    √w / d ≤ t * (w / d ^ 2) + δ ^ 2 / (t * (x ^ 2 + δ ^ 2)) + √w / δ := by
  have hxd : 0 < x ^ 2 + δ ^ 2 := by positivity
  by_cases h : δ ≤ |x|
  · exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hδ (h.trans hx)).trans
      (le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))
  · have ha : x ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2
    have hq : 1 / (2 * t) ≤ δ ^ 2 / (t * (x ^ 2 + δ ^ 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht.le]
    have he : (t * √w) ^ 2 = t ^ 2 * w := by rw [mul_pow, Real.sq_sqrt hw]
    have hy : √w / d ≤ t * (w / d ^ 2) + 1 / (2 * t) := by
      field_simp [hd.ne', ht.ne']
      nlinarith [sq_nonneg (t * √w - d), sq_nonneg (t * √w), he]
    exact hy.trans ((add_le_add le_rfl hq).trans
      (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg w) hδ.le)))

private theorem radial_auxiliary_mass_le (v A δ P : ℝ) (hv : v ≠ 0) (hδ : 0 < δ) :
    (∫ p in (0 : ℝ)..P, p / ((A - v ^ 2 * p ^ 2) ^ 2 + δ ^ 2)) ≤
      (2 * v ^ 2 * δ)⁻¹ * Real.pi := by
  rw [Real.integral_radialQuadraticLorentzian_eq_arctan v A δ P hv hδ.ne']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.arctan_lt_pi_div_two ((v ^ 2 * P ^ 2 - A) / δ), Real.arctan_lt_pi_div_two (A / δ)]

private theorem radialSingleResolvent_bound
    (v P W t : ℝ) (z : ℂ) (hv : v ≠ 0) (hP : 0 ≤ P) (hW : 0 ≤ W) (ht : 0 < t)
    (hz : ∀ p : ℝ, z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    let D := fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
    √W * (∫ p in (0 : ℝ)..P, p / ‖D p‖) ≤
      t * (W * ∫ p in (0 : ℝ)..P, p / Complex.normSq (D p)) +
        t * (Real.pi / (2 * v ^ 2)) + (√W / t ^ 2) * (P ^ 2 / 2) := by
  intro D
  let δ := t ^ 2
  have hd : 0 < δ := sq_pos_of_pos ht
  let L := fun p : ℝ => (z.re - v ^ 2 * p ^ 2) ^ 2 + δ ^ 2
  have hL (p : ℝ) : 0 < L p := by dsimp [L]; positivity
  have hDc : Continuous D := by unfold D; fun_prop
  have _hn (p : ℝ) : 0 ≤ Complex.normSq (D p) := Complex.normSq_nonneg _
  have hAc : Continuous fun p : ℝ => p / Complex.normSq (D p) :=
    continuous_id.div (Complex.continuous_normSq.comp hDc) (fun p => (Complex.normSq_pos.mpr (hz p)).ne')
  have hBc : Continuous fun p : ℝ => p / L p :=
    continuous_id.div (show Continuous L from by dsimp only [L]; fun_prop) (fun p => (hL p).ne')
  have h1c : Continuous fun p : ℝ => p / ‖D p‖ :=
    continuous_id.div hDc.norm (fun p => norm_ne_zero_iff.mpr (hz p))
  let a := t * W
  let b := δ ^ 2 / t
  let c := √W / δ
  have hbc : 0 ≤ b := by dsimp [b]; positivity
  have haux := mul_le_mul_of_nonneg_left (radial_auxiliary_mass_le v z.re δ P hv hd) hbc
  have hint : √W * (∫ p in (0 : ℝ)..P, p / ‖D p‖) ≤
      (∫ p in (0 : ℝ)..P, (a * (p / Complex.normSq (D p)) + b * (p / L p)) + c * p) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hP
      ((h1c.intervalIntegrable 0 P).const_mul _)
      ((((hAc.const_mul a).add (hBc.const_mul b)).add (continuous_id.const_mul c)).intervalIntegrable 0 P)
    intro p hp
    have hx : |z.re - v ^ 2 * p ^ 2| ≤ ‖D p‖ := by
      simpa only [D, Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (D p)
    have hh := mul_le_mul_of_nonneg_left (sqrt_div_le_smoothed_shell W t δ _ (‖D p‖)
      hW ht hd (norm_pos_iff.mpr (hz p)) hx) hp.1
    change √W * (p / ‖D p‖) ≤ a * (p / Complex.normSq (D p)) + b * (p / L p) + c * p
    rw [Complex.normSq_eq_norm_sq]
    dsimp [a, b, c, L]
    simp only [div_eq_mul_inv, mul_inv_rev] at hh ⊢
    simpa only [mul_add, mul_assoc, mul_left_comm, mul_comm] using hh
  rw [intervalIntegral.integral_add
      (f := fun p => a * (p / Complex.normSq (D p)) + b * (p / L p)) (g := fun p => c * p)
      ((hAc.const_mul a).add (hBc.const_mul b) |>.intervalIntegrable 0 P)
      ((continuous_id.const_mul c).intervalIntegrable 0 P),
    intervalIntegral.integral_add (f := fun p => a * (p / Complex.normSq (D p))) (g := fun p => b * (p / L p))
      ((hAc.const_mul a).intervalIntegrable 0 P) ((hBc.const_mul b).intervalIntegrable 0 P),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id] at hint
  have he : b * ((2 * v ^ 2 * δ)⁻¹ * Real.pi) = t * (Real.pi / (2 * v ^ 2)) := by
    dsimp [b, δ]
    field_simp
  rw [he] at haux
  dsimp only [a, c, δ] at hint
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hint
  linarith only [hint, haux, mul_assoc t W (∫ p in (0 : ℝ)..P, p / Complex.normSq (D p))]

/-- A bounded disorder-weighted squared radial resolvent implies a vanishing
square-root-weighted *absolute* single-resolvent integral. The center may move and
its imaginary part need not scale linearly with the weight. No pointwise bound on a
limiting inverse denominator at the clean pole is needed. -/
theorem tendsto_sqrt_mul_radialSingleResolvent_of_bounded_shell
    {ι : Type*} {l : Filter ι} (v P : ℝ) (w : ι → ℝ) (z : ι → ℂ)
    (hv : v ≠ 0) (hP : 0 ≤ P) (hw : Tendsto w l (nhdsWithin 0 (Set.Ioi 0)))
    (hz : ∀ᶠ q in l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0)
    (hM : l.IsBoundedUnder (· ≤ ·) fun q => w q *
      (∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))) :
    have _hi : ∀ᶠ q in l, IntervalIntegrable (fun p : ℝ =>
        p / ‖z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖) MeasureTheory.volume 0 P := by
      refine hz.mono ?_
      intro q hq
      exact (continuous_id.div (by fun_prop) (fun p => norm_ne_zero_iff.mpr (hq p))).intervalIntegrable _ _
    Tendsto (fun q => √(w q) * ∫ p in (0 : ℝ)..P, p / ‖z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)‖)
      l (nhds 0) := by
  intro hi
  obtain ⟨C, hC⟩ := hM
  change ∀ᶠ q in l, w q * (∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) ≤ C at hC
  let t := fun q => √(√(√|w q|))
  have hw0 := tendsto_nhdsWithin_iff.mp hw
  have ht : Tendsto t l (nhds 0) := by simpa only [t, abs_zero, Real.sqrt_zero] using hw0.1.abs.sqrt.sqrt.sqrt
  have hu := ((ht.mul_const C).add (ht.mul_const (Real.pi / (2 * v ^ 2)))).add
    ((ht.pow 2).mul_const (P ^ 2 / 2))
  have hu0 : Tendsto (fun q => t q * C + t q * (Real.pi / (2 * v ^ 2)) +
      (t q) ^ 2 * (P ^ 2 / 2)) l (nhds 0) := by simpa using hu
  apply squeeze_zero' _ _ hu0
  · refine (hw0.2.and hz).mono ?_
    intro q hq
    have _hw : 0 < w q := hq.1
    have _hz := hq.2
    exact mul_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg hP fun p hp =>
      div_nonneg hp.1 (norm_nonneg _))
  · refine hC.mp ?_
    refine (hw0.2.and hz).mono ?_
    intro q hdata
    have hq := hdata.1
    have hzq := hdata.2
    intro hCq
    have hwq : 0 < w q := hq
    have htq : 0 < t q := by dsimp [t]; positivity
    have ht2 : (t q) ^ 2 = √(√(w q)) := by
      dsimp only [t]
      rw [abs_of_pos hwq, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have ht4 : √(w q) / (t q) ^ 2 = (t q) ^ 2 := by
      rw [div_eq_iff (pow_ne_zero 2 htq.ne'), ht2, ← sq]
      exact (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    have h := radialSingleResolvent_bound v P (w q) (t q) (z q) hv hP hwq.le htq hzq
    simp only [ht4] at h
    exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCq htq.le) le_rfl) le_rfl)

end Lorentzian
