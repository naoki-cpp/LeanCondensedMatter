import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Width-scaled double poles

Unlike the positive Lorentzian, the squared complex inverse multiplied by the
width has zero limiting mass. A continuous regular factor preserves this
cancellation on a fixed symmetric window.
-/

namespace Lorentzian

open Filter Topology MeasureTheory

noncomputable section

private theorem doublePole_den_ne_zero (s x η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    (x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hz : s * η = 0 := by simpa using congrArg Complex.im h
  have hs' : s ≠ 0 := by intro e; simp [e] at hs
  exact (mul_ne_zero hs' hη) hz

private def doublePole (s x η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) : ℂ :=
  have _hd := doublePole_den_ne_zero s x η hs hη
  (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2

private theorem norm_doublePole (s x η : ℝ) (hs : s ^ 2 = 1) (hη : 0 < η) :
    ‖doublePole s x η hs hη.ne'‖ = spectralKernel x η := by
  have hn : ‖(x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I‖ ^ 2 = η ^ 2 + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    rw [← sq, ← sq, mul_pow, hs, one_mul, add_comm]
  simp only [doublePole, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
    norm_pow, norm_inv, inv_pow, hn, spectralKernel, ite_eq_right hη.ne', div_eq_mul_inv]

private theorem continuous_doublePole (s η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    Continuous (fun x : ℝ => doublePole s x η hs hη) := by
  simp only [doublePole]
  exact continuous_const.mul
    (((Complex.continuous_ofReal.add continuous_const).inv₀
      (fun x => doublePole_den_ne_zero s x η hs hη)).pow 2)

private theorem integral_doublePole (s radius η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    (∫ x in -radius..radius, doublePole s x η hs hη) =
      (η : ℂ) * (((( -radius : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹ -
        ((radius : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) := by
  let r (x : ℝ) : ℂ := ((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹
  have hderiv (x : ℝ) : HasDerivAt (fun y => -(η : ℂ) * r y) (doublePole s x η hs hη) x := by
    have hd : HasDerivAt (fun y : ℝ => (y : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const (((s * η : ℝ) : ℂ) * Complex.I)
    have _hn : (x : ℂ) + (s : ℂ) * η * Complex.I ≠ 0 := by
      simpa only [Complex.ofReal_mul] using doublePole_den_ne_zero s x η hs hη
    have hi := (hd.inv (doublePole_den_ne_zero s x η hs hη)).const_mul (-(η : ℂ))
    convert hi using 1
    simp [doublePole, inv_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((continuous_doublePole s η hs hη).intervalIntegrable (-radius) radius)]
  change -(η : ℂ) * r radius - (-(η : ℂ) * r (-radius)) = _
  rw [neg_mul, neg_mul, neg_sub_neg, ← mul_sub]

private theorem intervalIntegrable_doublePole (s radius η : ℝ)
    (hs : s ^ 2 = 1) (hη : 0 < η) :
    IntervalIntegrable (fun x => (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2)
      volume (-radius) radius :=
  (continuous_doublePole s η hs hη.ne').intervalIntegrable _ _

private theorem tendsto_integral_doublePole_zero (s radius : ℝ)
    (hs : s ^ 2 = 1) (hradius : 0 < radius) :
    have _hi (η : ℝ) (hη : 0 < η) := intervalIntegrable_doublePole s radius η hs hη
    Tendsto (fun η : ℝ => ∫ x in -radius..radius, (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro _hi
  have _hn (x : ℝ) (hx : x ≠ 0) (η : ℝ) :
      (x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h
    exact hx (by simpa using congrArg Complex.re h)
  have _hneg := neg_ne_zero.mpr hradius.ne'
  have hcont (x : ℝ) (hx : x ≠ 0) :
      ContinuousAt (fun η : ℝ => ((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · fun_prop
    · simpa using (Complex.ofReal_ne_zero.mpr hx)
  have hC : ContinuousAt (fun η : ℝ => (η : ℂ) *
      ((((-radius : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹ -
        ((radius : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹)) 0 :=
    Complex.continuous_ofReal.continuousAt.mul
      ((hcont (-radius) (neg_ne_zero.mpr hradius.ne')).sub (hcont radius hradius.ne'))
  have h := hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [Complex.ofReal_zero, zero_mul] at h
  apply h.congr'
  exact (show ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).mono
    fun η hη => (integral_doublePole s radius η hs hη.ne').symm

/-- On either spectral side the weighted double pole is integrable for all
sufficiently small positive widths and its integral tends to zero. -/
theorem tendsto_integral_width_mul_inv_sq_mul_zero
    (factor : ℝ × ℝ → ℂ) (s radius : ℝ) (hs : s ^ 2 = 1) (hradius : 0 < radius)
    (hrectangle : ∃ ηMax : ℝ, 0 < ηMax ∧
      ContinuousOn factor (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) ηMax)) :
    Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun x : ℝ =>
        (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η)) volume (-radius) radius := by
  rcases hrectangle with ⟨ηMax, hηMax, hfactor⟩
  have hi : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ), IntervalIntegrable (fun x : ℝ =>
      (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η)) volume (-radius) radius ∧
      ContinuousOn (fun x : ℝ => factor (x, η)) (Set.uIcc (-radius) radius) := by
    filter_upwards [Ioo_mem_nhdsGT hηMax] with η hη
    have h : ContinuousOn (fun x : ℝ => factor (x, η)) (Set.uIcc (-radius) radius) := by
      rw [Set.uIcc_of_le (neg_le_self hradius.le)]
      exact hfactor.comp (by fun_prop) (fun x hx => ⟨hx, hη.1.le, hη.2.le⟩)
    exact ⟨((continuous_doublePole s η hs hη.1.ne').continuousOn.mul h).intervalIntegrable, h⟩
  refine ⟨?_, hi.mono fun _ h => h.1⟩
  have hbound : Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      spectralKernel x η * ‖factor (x, η) - factor (0, 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := tendsto_integral_spectralKernel_mul_rclike (fun p => ‖factor p - factor (0, 0)‖)
      radius hradius ⟨ηMax, hηMax, (hfactor.sub continuousOn_const).norm⟩
    simpa only [RCLike.ofReal_real_eq_id, id_eq, sub_self, norm_zero, smul_zero] using h
  have herror : Tendsto (fun η : ℝ => (∫ x in -radius..radius,
      (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η)) -
      (∫ x in -radius..radius,
        (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2) * factor (0, 0)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
    filter_upwards [hi, self_mem_nhdsWithin] with η h hη
    have h₂ : IntervalIntegrable (fun x => doublePole s x η hs (ne_of_gt hη) * factor (0, 0))
        volume (-radius) radius :=
      ((continuous_doublePole s η hs (ne_of_gt hη)).mul_const (factor (0, 0))).intervalIntegrable _ _
    change ‖(∫ x in -radius..radius,
        (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η)) -
      (∫ x in -radius..radius, doublePole s x η hs (ne_of_gt hη)) * factor (0, 0)‖ ≤ _
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub h.1 h₂]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · filter_upwards with x hx
      change ‖doublePole s x η hs (ne_of_gt hη) * factor (x, η) -
        doublePole s x η hs (ne_of_gt hη) * factor (0, 0)‖ ≤ _
      rw [← mul_sub, norm_mul, norm_doublePole s x η hs hη]
    · exact ((continuous_spectralKernel_fixed_broadening η (ne_of_gt hη)).continuousOn.mul
        (h.2.sub continuousOn_const).norm).intervalIntegrable
  have hconst := (tendsto_integral_doublePole_zero s radius hs hradius).mul_const (factor (0, 0))
  simpa only [sub_add_cancel, zero_mul, add_zero] using herror.add hconst

end
end Lorentzian
