import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.Analysis.Lorentzian.SingleResolvent

set_option linter.style.header false

/-!
# On-shell subtraction on a radial disk

A single retarded or advanced resolvent has a nonzero shell contribution even
though its square-root-disorder-weighted absolute integral can tend to zero.
Subtract the numerator at the clean shell before taking the limit. The
constant channel is evaluated by the logarithmic primitive; the remainder
is an ordinary integral of a continuous divided difference. The cutoff is
fixed throughout.
-/

namespace RadialResolvent

open MeasureTheory Filter
noncomputable section

private theorem tendsto_log_sub_endpoint {ι : Type*} {l : Filter ι} (z : ι → ℂ)
    (a X : ℝ) (ha : 0 < a) (hx : a < X) (hz : Tendsto z l (nhds (a : ℂ)))
    (upper : Bool) (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0) :
    Tendsto (fun q => Complex.log (z q - (X : ℂ)) - Complex.log (z q)) l
      (nhds (Complex.mk (Real.log (X - a) - Real.log a)
        (if upper then Real.pi else -Real.pi))) := by
  have hd := hz.sub_const (X : ℂ)
  have hre : ((a : ℂ) - X).re < 0 := by simpa using sub_neg.mpr hx
  have him : ((a : ℂ) - X).im = 0 := by simp
  have hn : (a : ℂ) - X ≠ 0 := by intro h; simp [h] at hre
  have harg : Tendsto (fun q => (z q - (X : ℂ)).arg) l
      (nhds (if upper then Real.pi else -Real.pi)) := by
    cases upper with
    | true =>
      apply (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp
      apply tendsto_nhdsWithin_iff.mpr ⟨hd, ?_⟩
      filter_upwards [hs] with q hq
      simpa using le_of_lt hq
    | false =>
      apply (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp
      apply tendsto_nhdsWithin_iff.mpr ⟨hd, ?_⟩
      filter_upwards [hs] with q hq
      simpa using hq
  have hlog : Tendsto (fun q => Complex.log (z q - (X : ℂ))) l
      (nhds (Complex.mk (Real.log (X - a)) (if upper then Real.pi else -Real.pi))) := by

    have e : ‖(a : ℂ) - X‖ = X - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx)]
      ring
    have hr := hd.norm.log (norm_ne_zero_iff.mpr hn)
    rw [e] at hr
    have h := hr.ofReal.add (harg.ofReal.mul_const Complex.I)
    have he (x y : ℝ) : (x : ℂ) + (y : ℂ) * Complex.I = Complex.mk x y := by apply Complex.ext <;> simp
    simpa only [← Complex.log_re, ← Complex.log_im, Complex.re_add_im, he] using h
  have h0 := (continuousAt_clog (show (a : ℂ) ∈ Complex.slitPlane from
    Complex.mem_slitPlane_iff.mpr (Or.inl ha))).tendsto.comp hz
  have hf := hlog.sub h0
  rw [← Complex.ofReal_log ha.le] at hf
  have hsub (x y t : ℝ) : Complex.mk x y - (t : ℂ) = Complex.mk (x - t) y := by
    apply Complex.ext <;> simp
  rw [hsub] at hf
  exact hf

/-- Upper/lower hard-cutoff boundary of the constant radial numerator for
any path whose pole center approaches an interior shell from the stated
half-plane. Its imaginary part has the sign opposite the incoming width. -/
theorem tendsto_integral_radial_constant_interior {ι : Type*} {l : Filter ι}
    (v P a : ℝ) (z : ι → ℂ) (hv : v ≠ 0) (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2)
    (hz : Tendsto z l (nhds (a : ℂ))) (upper : Bool)
    (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0) :
    Tendsto (fun q => ∫ p in (0 : ℝ)..P,
      (p : ℂ) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) l
      (nhds (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a)
          (if upper then Real.pi else -Real.pi))) := by
  apply ((tendsto_log_sub_endpoint z a _ ha hcut hz upper hs).const_mul _).congr'
  filter_upwards [hs] with q hq
  have hi : (z q).im ≠ 0 := by cases upper with
    | false => exact LT.lt.ne hq
    | true => exact LT.lt.ne' hq
  simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero, sub_zero] using
    (integral_eq_log v P (z q) hv hi).symm

/-- A regular numerator at the clean pole gives an ordinary subtracted integral plus
the explicit boundary of the constant channel. Here `f₀` is its shell value and
`H` its continuous divided difference in squared momentum. It suffices that the
center drift be bounded by a multiple of the square root of the vanishing weight
and that the weighted pair mass be bounded; no convergence of the unweighted
single *absolute* resolvent is assumed. -/
theorem tendsto_integral_radial_subtracted {ι : Type*} {l : Filter ι}
    (v P a : ℝ) (z : ι → ℂ) (w : ι → ℝ) (hv : v ≠ 0) (hP : 0 ≤ P)
    (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2) (hz : Tendsto z l (nhds (a : ℂ)))
    (upper : Bool) (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0)
    (hw : Tendsto w l (nhdsWithin 0 (Set.Ioi 0)))
    (C : ℝ) (hC : ∀ᶠ q in l, ‖z q - a‖ ≤ C * √(w q))
    (hM : l.IsBoundedUnder (· ≤ ·) fun q => w q *
      (∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))))
    (f₀ : ℂ) (H : ℝ → ℂ) (hH : Continuous H) :
    Tendsto (fun q => ∫ p in (0 : ℝ)..P, (p : ℂ) *
      (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) l
      (nhds (f₀ * (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a)
          (if upper then Real.pi else -Real.pi)) - ∫ p in (0 : ℝ)..P, (p : ℂ) * H p)) := by
  let D q (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  let A q := ∫ p in (0 : ℝ)..P, p / ‖D q p‖
  let B q := ∫ p in (0 : ℝ)..P, (p : ℂ) * H p * (D q p)⁻¹
  have hd : ∀ᶠ q in l, ∀ p, D q p ≠ 0 := by
    filter_upwards [hs] with q hq p
    apply sub_ofReal_ne_zero
    cases upper with
    | false => exact LT.lt.ne hq
    | true => exact LT.lt.ne' hq
  have hsmall := Lorentzian.tendsto_sqrt_mul_radialSingleResolvent_of_bounded_shell
    v P w z hv hP hw hd hM
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := P)).bddAbove_image hH.norm.continuousOn
  have HK (p : ℝ) (hp : p ∈ Set.Icc 0 P) : ‖H p‖ ≤ K := hK (Set.mem_image_of_mem _ hp)
  have hDc (q : ι) : Continuous (D q) := by dsimp [D]; fun_prop
  have hB (q : ι) (hq : ∀ p, D q p ≠ 0) : ‖B q‖ ≤ K * A q := by
    rw [show K * A q = ∫ p in (0 : ℝ)..P, K * (p / ‖D q p‖) from
      (intervalIntegral.integral_const_mul _ _).symm]
    apply intervalIntegral.norm_integral_le_of_norm_le hP _ (((continuous_id.div (hDc q).norm
      (fun p => norm_ne_zero_iff.mpr (hq p))).const_mul K).intervalIntegrable _ _)
    filter_upwards with p hp
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    change p * ‖H p‖ * ‖D q p‖⁻¹ ≤ K * (p / ‖D q p‖)
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm K p]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (HK p ⟨hp.1.le, hp.2⟩) hp.1.le) (inv_nonneg.mpr (norm_nonneg _))
  have herr : Tendsto (fun q => (z q - a) * B q) l (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ (by
      simpa only [mul_zero] using (hsmall.const_mul (C * K)) : Tendsto (fun q => C * K * (√(w q) * A q)) l (nhds 0))
    filter_upwards [hd, hC] with q hq hc
    rw [norm_mul, show C * K * (√(w q) * A q) = (C * √(w q)) * (K * A q) by ring]
    exact mul_le_mul hc (hB q hq) (norm_nonneg _) ((norm_nonneg _).trans hc)
  have hc := tendsto_integral_radial_constant_interior v P a z hv ha hcut hz upper hs
  have ht := ((hc.const_mul f₀).sub_const (∫ p in (0 : ℝ)..P, (p : ℂ) * H p)).add herr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hd] with q hq
  let k (p : ℝ) := (p : ℂ) * (D q p)⁻¹
  let b (p : ℝ) := (p : ℂ) * H p
  have hk : Continuous k := Complex.continuous_ofReal.mul ((hDc q).inv₀ hq)
  have hb : Continuous b := Complex.continuous_ofReal.mul hH
  have hi : IntervalIntegrable (fun p => f₀ * k p - b p) volume 0 P :=
    ((hk.const_mul f₀).sub hb).intervalIntegrable 0 P
  have hj : IntervalIntegrable (fun p => (z q - a) * (b p * (D q p)⁻¹)) volume 0 P :=
    ((hb.mul ((hDc q).inv₀ hq)).const_mul (z q - a)).intervalIntegrable 0 P
  change f₀ * (∫ p in (0 : ℝ)..P, k p) - (∫ p in (0 : ℝ)..P, b p) +
    (z q - a) * (∫ p in (0 : ℝ)..P, b p * (D q p)⁻¹) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hk.const_mul f₀).intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    ← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp [k, b, D]
  have hn := hq p
  dsimp [D] at hn
  field_simp [hn]
  ring

end
end RadialResolvent
