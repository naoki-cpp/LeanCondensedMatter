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

private def doublePole (s x η : ℝ) : ℂ :=
  (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2

private theorem doublePole_den_ne_zero (s x η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    (x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hz : s * η = 0 := by simpa using congrArg Complex.im h
  have hs' : s ≠ 0 := by intro e; simp [e] at hs
  exact (mul_ne_zero hs' hη) hz

private theorem norm_doublePole (s x η : ℝ) (hs : s ^ 2 = 1) (hη : 0 < η) :
    ‖doublePole s x η‖ = spectralKernel x η := by
  rw [doublePole, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
    norm_pow, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  rw [show s * η * (s * η) = η ^ 2 by calc
    _ = s ^ 2 * η ^ 2 := by ring
    _ = _ := by rw [hs, one_mul]]
  unfold spectralKernel
  rw [div_eq_mul_inv, add_comm]; ring_nf

private theorem continuous_doublePole (s η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    Continuous (fun x : ℝ => doublePole s x η) := by
  unfold doublePole
  exact continuous_const.mul
    (((Complex.continuous_ofReal.add continuous_const).inv₀
      (fun x => doublePole_den_ne_zero s x η hs hη)).pow 2)

private theorem integral_doublePole (s radius η : ℝ) (hs : s ^ 2 = 1) (hη : η ≠ 0) :
    (∫ x in -radius..radius, doublePole s x η) =
      (η : ℂ) * (((( -radius : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹ -
        ((radius : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) := by
  let r (x : ℝ) : ℂ := ((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹
  have hderiv (x : ℝ) : HasDerivAt (fun y => -(η : ℂ) * r y) (doublePole s x η) x := by
    have hd : HasDerivAt (fun y : ℝ => (y : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const (((s * η : ℝ) : ℂ) * Complex.I)
    have hi := (hd.inv (doublePole_den_ne_zero s x η hs hη)).const_mul (-(η : ℂ))
    convert hi using 1
    simp [doublePole, inv_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((continuous_doublePole s η hs hη).intervalIntegrable (-radius) radius)]
  change -(η : ℂ) * r radius - (-(η : ℂ) * r (-radius)) = _
  dsimp [r]
  ring

private theorem tendsto_integral_doublePole_zero (s radius : ℝ)
    (hs : s ^ 2 = 1) (hradius : 0 < radius) :
    Tendsto (fun η : ℝ => ∫ x in -radius..radius, doublePole s x η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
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
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with η hη
  exact (integral_doublePole s radius η hs (ne_of_gt hη)).symm

/-- A width-scaled squared complex inverse, on either spectral side, has
vanishing fixed-window integral against a continuous regular factor. The
absolute kernel is the Lorentzian, but the complex integral of a constant
factor tends to zero; continuity controls the remaining factor error. -/
theorem tendsto_integral_width_mul_inv_sq_mul_zero
    (factor : ℝ × ℝ → ℂ) (s radius : ℝ) (hs : s ^ 2 = 1) (hradius : 0 < radius)
    (hrectangle : ∃ ηMax : ℝ, 0 < ηMax ∧
      ContinuousOn factor (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) ηMax)) :
    Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      (η : ℂ) * (((x : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * factor (x, η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rcases hrectangle with ⟨ηMax, hηMax, hfactor⟩
  let err : ℝ × ℝ → ℂ := fun p => (‖factor p - factor (0, 0)‖ : ℂ)
  have herr : ContinuousOn err (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) ηMax) :=
    Complex.continuous_ofReal.comp_continuousOn (hfactor.sub continuousOn_const).norm
  have hmajor := tendsto_integral_spectralKernel_mul err radius hradius ⟨ηMax, hηMax, herr⟩
  have herr0 : err (0, 0) = 0 := by simp [err]
  rw [herr0, smul_zero] at hmajor
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hmajor
  have hbound : Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      spectralKernel x η * ‖factor (x, η) - factor (0, 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simp only [Function.comp_def, Complex.zero_re] at hreal
    simpa only [err, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      using hreal
  have herror : Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      doublePole s x η * (factor (x, η) - factor (0, 0)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds hηMax)] with η hη hsmall
    have hsli : ContinuousOn (fun x : ℝ => factor (x, η)) (Set.uIcc (-radius) radius) := by
      rw [Set.uIcc_of_le (by linarith : -radius ≤ radius)]
      exact hfactor.comp (by fun_prop) (fun x hx => ⟨hx, hη.le, hsmall.le⟩)
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · filter_upwards with x hx
      rw [norm_mul, norm_doublePole s x η hs hη]
    · exact ((continuous_spectralKernel_fixed_broadening η hη.ne').continuousOn.mul
        (hsli.sub continuousOn_const).norm).intervalIntegrable
  have hconst := (tendsto_integral_doublePole_zero s radius hs hradius).mul_const (factor (0, 0))
  have hsum := herror.add hconst
  simp only [zero_mul, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds hηMax)] with η hη hsmall
  have hsli : ContinuousOn (fun x : ℝ => factor (x, η)) (Set.uIcc (-radius) radius) := by
    rw [Set.uIcc_of_le (by linarith : -radius ≤ radius)]
    exact hfactor.comp (by fun_prop) (fun x hx => ⟨hx, hη.le, hsmall.le⟩)
  have hi : ContinuousOn (fun x : ℝ => doublePole s x η) (Set.uIcc (-radius) radius) :=
    (continuous_doublePole s η hs hη.ne').continuousOn
  have h₁ : IntervalIntegrable (fun x => doublePole s x η * (factor (x, η) - factor (0, 0)))
      volume (-radius) radius := (hi.mul (hsli.sub continuousOn_const)).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => doublePole s x η * factor (0, 0))
      volume (-radius) radius := (hi.mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_congr
  intro x _
  unfold doublePole
  ring

end
end Lorentzian
