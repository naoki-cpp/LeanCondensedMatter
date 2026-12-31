import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.RadialMoments
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.ShellDecay
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false

/-!
# Finite Hankel projection of the zeroth Bessel function

A two-frequency Lagrange identity removes the apparent pole at unit frequency
before interchanging the two bounded integrals. The resulting cutoff error is
controlled on the entire interval from the origin, including the boundary layer.
-/

namespace BesselRadialMoments

noncomputable section
open BesselHypergeometric PolarRadialKernels MeasureTheory Filter
open scoped Topology

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)

theorem continuous_besselJ_zero_real : Continuous J₀ :=
  continuous_iff_continuousAt.mpr fun x => (besselJ_zero_hasDerivAt x).comp_ofReal.continuousAt

theorem continuous_besselJ_one_real : Continuous J₁ :=
  continuous_iff_continuousAt.mpr fun x => (besselJ_one_hasDerivAt x).comp_ofReal.continuousAt

theorem hasDerivAt_scaled_besselJ_zero (p t : ℝ) :
    HasDerivAt (fun x : ℝ => J₀ (p * x)) (-(p : ℂ) * J₁ (p * t)) t := by
  have h := (besselJ_zero_hasDerivAt (↑(p * t) : ℂ)).comp_ofReal.scomp t
    ((hasDerivAt_id' t).const_mul p)
  simpa [Function.comp_def, Complex.real_smul] using h

theorem hasDerivAt_mul_scaled_besselJ_one (p t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) * J₁ (p * x))
      ((p : ℂ) * t * J₀ (p * t)) t := by
  have h := (besselJ_one_hasDerivAt (↑(p * t) : ℂ)).comp_ofReal.scomp t
    ((hasDerivAt_id' t).const_mul p)
  have hr : 2 * J₁ (p * t) = (↑(p * t) : ℂ) *
      (J₀ (p * t) + Complex.besselJ 2 (↑(p * t) : ℂ)) := by
    simpa using besselJ_nat_recurrence 0 (↑(p * t) : ℂ)
  apply (((hasDerivAt_id' t).ofReal_comp).mul h).congr_deriv
  simp only [Function.comp_apply, Complex.real_smul, mul_one, Complex.ofReal_one,
    Complex.ofReal_mul] at *
  linear_combination hr / 2

theorem intervalIntegrable_hankelIntegrand (L s : ℝ) :
    IntervalIntegrable (fun t => J₀ t * ((L : ℂ) * J₁ (L * t))) volume 0 s :=
  (continuous_besselJ_zero_real.mul (continuous_const.mul
    (continuous_besselJ_one_real.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _

/-- The finite order-zero Hankel projection of the unit-frequency shell,
multiplied by the radius. -/
def hankelShellProjection (L s : ℝ) : ℂ :=
  have _hi := intervalIntegrable_hankelIntegrand L s
  ∫ t in (0 : ℝ)..s, J₀ t * ((L : ℂ) * J₁ (L * t))

theorem continuous_hankelShellProjection (L : ℝ) : Continuous (hankelShellProjection L) :=
  intervalIntegral.continuous_primitive (continuous_besselJ_zero_real.mul (continuous_const.mul
    (continuous_besselJ_one_real.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0

private theorem lommel_integral (p s : ℝ) :
    (1 - (p : ℂ) ^ 2) * (∫ t in (0 : ℝ)..s, (t : ℂ) * J₀ t * J₀ (p * t)) =
      (s : ℂ) * (J₁ s * J₀ (p * s) - (p : ℂ) * J₀ s * J₁ (p * s)) := by
  have hi : IntervalIntegrable (fun t : ℝ => (t : ℂ) * J₀ t * J₀ (p * t)) volume 0 s :=
    ((Complex.continuous_ofReal.mul continuous_besselJ_zero_real).mul
      (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  let F (t : ℝ) := (t : ℂ) * J₁ t * J₀ (p * t) - (p : ℂ) * J₀ t * (t * J₁ (p * t))
  have hd (t : ℝ) : HasDerivAt F ((1 - (p : ℂ) ^ 2) * (t * J₀ t * J₀ (p * t))) t := by
    have h₁ : HasDerivAt (fun x : ℝ => (x : ℂ) * J₁ x) (t * J₀ t) t := by
      simpa using hasDerivAt_mul_scaled_besselJ_one 1 t
    apply ((h₁.mul (hasDerivAt_scaled_besselJ_zero p t)).sub
      (((besselJ_zero_hasDerivAt t).comp_ofReal.const_mul (p : ℂ)).mul
        (hasDerivAt_mul_scaled_besselJ_one p t))).congr_deriv
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hi.const_mul _)]
  simp only [F, Complex.ofReal_zero, zero_mul, mul_zero]
  ring

/-- Off-shell Bessel minor, extended by zero on the measure-zero set `p² = 1`.
The integral below is independent of this choice of representative. -/
def besselMinor (s p : ℝ) : ℂ :=
  if 1 - (p : ℂ) ^ 2 = 0 then 0 else
    (p : ℂ) * (J₁ s * J₀ (p * s) - (p : ℂ) * J₀ s * J₁ (p * s)) / (1 - (p : ℂ) ^ 2)

/-- Fubini on compact radial rectangles, with each section integrable. -/
theorem integral_continuous_swap (f : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry f))
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..R, f x s) =
      ∫ s in (0 : ℝ)..R, ∫ x in (0 : ℝ)..L, f x s := by
  have hx (x : ℝ) : IntervalIntegrable (f x) volume 0 R :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hs (s : ℝ) : IntervalIntegrable (fun x => f x s) volume 0 L :=
    (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have _hix (x : ℝ) : Integrable (f x) (volume.restrict (Set.Ioc 0 R)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hx x)
  have _his (s : ℝ) : Integrable (fun x => f x s) (volume.restrict (Set.Ioc 0 L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (hs s)
  have _hx : IntervalIntegrable (fun x => ∫ s in (0 : ℝ)..R, f x s) volume 0 L :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _).intervalIntegrable _ _
  have _hs : IntervalIntegrable (fun s => ∫ x in (0 : ℝ)..L, f x s) volume 0 R :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => f x s) (hc.comp continuous_swap) _ _).intervalIntegrable _ _
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 R))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have _hleft : Integrable (fun x => ∫ s in Set.Ioc 0 R, f x s)
      (volume.restrict (Set.Ioc 0 L)) := hi.integral_prod_left
  have _hright : Integrable (fun s => ∫ x in Set.Ioc 0 L, f x s)
      (volume.restrict (Set.Ioc 0 R)) := hi.integral_prod_right
  have _hxSet : IntervalIntegrable (fun x => ∫ s in Set.Ioc 0 R, f x s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr _hleft
  have _hsSet : IntervalIntegrable (fun s => ∫ x in Set.Ioc 0 L, f x s) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr _hright
  simp only [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hR]
  exact integral_integral_swap hi

/-- Removal of the coincident-frequency pole by the two-frequency Bessel identity.
The minor is integrable even when the cutoff crosses the pole. -/
theorem integral_bessel_minor (L s : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    IntervalIntegrable (besselMinor s) volume 0 L ∧
      (s : ℂ) * (∫ p in (0 : ℝ)..L, besselMinor s p) = hankelShellProjection L s := by
  let f (p t : ℝ) := (p : ℂ) * ((t : ℂ) * J₀ t * J₀ (p * t))
  have hc : Continuous (Function.uncurry f) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_besselJ_zero_real.comp continuous_snd)).mul
        (continuous_besselJ_zero_real.comp (continuous_fst.mul continuous_snd)))
  have _hweight (p : ℝ) : IntervalIntegrable (fun t : ℝ => (t : ℂ) * J₀ t * J₀ (p * t))
      volume 0 s :=
    ((Complex.continuous_ofReal.mul continuous_besselJ_zero_real).mul
      (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi : IntervalIntegrable (fun p => ∫ t in (0 : ℝ)..s, f p t) volume 0 L :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 s).intervalIntegrable _ _
  have he : (fun p => (s : ℂ) * besselMinor s p) =ᵐ[volume.restrict (Set.uIoc 0 L)]
      (fun p => ∫ t in (0 : ℝ)..s, f p t) := by
    rw [Set.uIoc_of_le hL]
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1),
      ae_restrict_mem measurableSet_Ioc] with p hp hp'
    have hn : 1 - (p : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show 1 - p ^ 2 ≠ 0 by
        intro h
        apply hp
        nlinarith [hp'.1])
    simp only [besselMinor, ite_eq_right hn, f, intervalIntegral.integral_const_mul (p : ℂ)]
    field_simp
    linear_combination -p * lommel_integral p s
  have hm : IntervalIntegrable (besselMinor s) volume 0 L := by
    by_cases hz : s = 0
    · subst s
      rw [show besselMinor 0 = fun _ => 0 from by
        funext p
        simp [besselMinor, Complex.besselJ_zero]]
      exact intervalIntegrable_const
    have hn := Complex.ofReal_ne_zero.mpr hz
    simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using
      (hi.congr_ae he.symm).const_mul (s : ℂ)⁻¹
  refine ⟨hm, ?_⟩
  calc
    _ = ∫ p in (0 : ℝ)..L, ∫ t in (0 : ℝ)..s, f p t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae_restrict he
    _ = ∫ t in (0 : ℝ)..s, ∫ p in (0 : ℝ)..L, f p t := by
      exact integral_continuous_swap f hc hL hs
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      have hd (p : ℝ) : HasDerivAt (fun x : ℝ => J₀ t * (x * J₁ (t * x))) (f p t) p := by
        apply ((hasDerivAt_mul_scaled_besselJ_one t p).const_mul (J₀ t)).congr_deriv
        dsimp only [f]
        rw [mul_comm t p]
        ring
      change (∫ p in (0 : ℝ)..L, f p t) = _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun p => f p t) (fun p _ => hd p)
        ((hc.comp (continuous_id.prodMk (continuous_const (y := t)))).intervalIntegrable _ _)]
      simp [mul_comm t L]

private theorem projection_by_parts (L s : ℝ) :
    hankelShellProjection L s = 1 - J₀ s * J₀ (L * s) -
      ∫ t in (0 : ℝ)..s, J₁ t * J₀ (L * t) := by
  have _hi : IntervalIntegrable (fun t => J₁ t * J₀ (L * t)) volume 0 s :=
    (continuous_besselJ_one_real.mul
      (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have _hneg : IntervalIntegrable (fun t => -J₁ t * -J₀ (L * t)) volume 0 s := by
    simpa only [neg_mul_neg] using _hi
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := s) (u := J₀) (v := fun t => -J₀ (L * t))
    (u' := fun t => -J₁ t) (v' := fun t => (L : ℂ) * J₁ (L * t))
    (fun t _ => (besselJ_zero_hasDerivAt t).comp_ofReal)
    (fun t _ => (hasDerivAt_scaled_besselJ_zero L t).neg.congr_deriv (by ring))
    (continuous_besselJ_one_real.neg.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_besselJ_one_real.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  unfold hankelShellProjection
  rw [h]
  simp only [mul_zero, Complex.ofReal_zero, Complex.besselJ_zero, ite_true, neg_mul_neg]
  ring

theorem norm_besselJ_zero_le_one (x : ℝ) : ‖J₀ x‖ ≤ 1 := by
  have h := polarFourierAngularKernel_norm_le 0 x
  rw [polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.pi)).mp (by simpa using h)

theorem tendsto_scaled_besselJ_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L : ℝ => J₀ (L * x)) atTop (𝓝 0) := by
  have h := (tendsto_polarFourierAngularKernel 0).comp (tendsto_id.atTop_mul_const hx)
  have hn : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa only [Function.comp_def, id_eq, polarFourierAngularKernel_eq_besselJ, pow_zero, mul_one, Nat.cast_zero,
    mul_div_cancel_left₀ _ hn, zero_div] using h.div_const ((2 * Real.pi : ℝ) : ℂ)

/-- On bounded positive intervals the projection converges under any
integrable weight, despite vanishing identically at the origin. -/
theorem tendsto_integral_mul_hankelShellProjection (R : ℝ) (hR : 0 ≤ R) (g : ℝ → ℂ)
    (hg : IntervalIntegrable g volume 0 R) :
    Tendsto (fun L => ∫ s in (0 : ℝ)..R, g s * hankelShellProjection L s) atTop
      (𝓝 (∫ s in (0 : ℝ)..R, g s)) := by
  have _hi (L : ℝ) : IntervalIntegrable (fun s => g s * hankelShellProjection L s) volume 0 R :=
    hg.mul_continuousOn (continuous_hankelShellProjection L).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    continuous_besselJ_one_real.continuousOn
  have hF (L : ℝ) : Continuous (fun t => J₁ t * J₀ (L * t)) :=
    continuous_besselJ_one_real.mul (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))
  have _hF (L s : ℝ) := (hF L).intervalIntegrable (μ := volume) 0 s
  have hb (L t : ℝ) (ht : t ∈ Set.Icc 0 R) : ‖J₁ t * J₀ (L * t)‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_le_one _)).trans (hB t ht)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖g t‖ * (2 + B * R))
  · refine Eventually.of_forall fun L => ?_
    rw [Set.uIoc_of_le hR]
    simp_rw [projection_by_parts]
    refine hg.aestronglyMeasurable.mul (g := fun s => 1 - J₀ s * J₀ (L * s) -
      ∫ t in (0 : ℝ)..s, J₁ t * J₀ (L * t)) ?_
    exact (continuous_const.sub (continuous_besselJ_zero_real.mul
      (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))) |>.sub
      (intervalIntegral.continuous_primitive (hF L).intervalIntegrable 0)).aestronglyMeasurable
  · refine Eventually.of_forall fun L => Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hR] at hs
    rw [norm_mul, projection_by_parts]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
    · rw [norm_one, norm_mul]
      exact (add_le_add le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_le_one _)).trans (norm_besselJ_zero_le_one _))).trans
        (by norm_num)
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
      · rw [Set.uIoc_of_le hs.1.le]
        exact fun t ht => hb L t ⟨ht.1.le, ht.2.trans hs.2⟩
      · rw [sub_zero, abs_of_pos hs.1]
        exact mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hB s ⟨hs.1.le, hs.2⟩))
  · exact hg.norm.mul_const _
  · refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hR] at hs
    have hz : Tendsto (fun L => ∫ t in (0 : ℝ)..s, J₁ t * J₀ (L * t)) atTop
        (𝓝 (∫ _ in (0 : ℝ)..s, (0 : ℂ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
        (Eventually.of_forall fun L => (hF L).aestronglyMeasurable)
      · refine Eventually.of_forall fun L => Eventually.of_forall fun t ht => ?_
        rw [Set.uIoc_of_le hs.1.le] at ht
        exact hb L t ⟨ht.1.le, ht.2.trans hs.2⟩
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun t ht => ?_
        rw [Set.uIoc_of_le hs.1.le] at ht
        simpa using (tendsto_scaled_besselJ_zero ht.1).const_mul (J₁ t)
    simp_rw [projection_by_parts]
    simpa only [intervalIntegral.integral_zero, mul_zero, sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_scaled_besselJ_zero hs.1).const_mul (J₀ s))).sub hz).const_mul (g s)

end
end BesselRadialMoments
