import LeanCondensedMatter.Math.Analysis.Calculus.IntervalConcentration
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import Mathlib.Topology.Order.ProjIcc

set_option linter.style.header false

/-!
# Regular-factor extraction for a Lorentzian pole

On a fixed symmetric energy window the positive-width spectral kernel concentrates
at zero with limiting mass π. Its shape is one half of the Poisson kernel in
DLMF §1.15(v), Eq. (1.15.33); the mass of the full kernel there is 2π.
-/

namespace Lorentzian

open Filter MeasureTheory
open scoped Interval Topology

/-- On the width interval of continuity the kernel times the regular factor is integrable. -/
theorem eventually_intervalIntegrable_spectralKernel_mul
    {𝕜 : Type*} [RCLike 𝕜] (factor : ℝ × ℝ → 𝕜) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧
      ContinuousOn factor (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax)) :
    ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun x => (spectralKernel x η : 𝕜) * factor (x, η)) volume (-radius) radius := by
  obtain ⟨ηMax, hηMax, hf⟩ := hrectangle
  filter_upwards [Ioo_mem_nhdsGT hηMax] with η hη
  have hk : Continuous (fun x : ℝ => (spectralKernel x η : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_spectralKernel_fixed_broadening η hη.1.ne')
  have hc : ContinuousOn (fun x : ℝ => factor (x, η)) (Set.uIcc (-radius) radius) := by
    rw [Set.uIcc_of_le (neg_le_self hradiusPos.le)]
    exact hf.comp (by fun_prop) (fun x hx => ⟨hx, hη.1.le, hη.2.le⟩)
  exact (hk.continuousOn.mul hc).intervalIntegrable

/-- The fixed-window convolution with the Lorentzian spectral kernel extracts the
real or complex value at the pole for a factor continuous on a compact nonnegative-broadening
rectangle of some positive width. No negative-broadening continuity is needed. -/
theorem tendsto_integral_spectralKernel_mul_rclike
    {𝕜 : Type*} [RCLike 𝕜] (factor : ℝ × ℝ → 𝕜) (radius : ℝ)
    (hradiusPos : 0 < radius)
    (hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧
      ContinuousOn factor
        (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax)) :
    have _hi := eventually_intervalIntegrable_spectralKernel_mul factor radius hradiusPos hrectangle
    Tendsto
      (fun broadening : ℝ =>
        ∫ offset in -radius..radius,
          (spectralKernel offset broadening : 𝕜) * factor (offset, broadening))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi • factor (0, 0))) := by
  intro _hi
  rcases hrectangle with ⟨etaMax, hetaMax, hrectangle⟩
  let I := Set.projIcc (-radius) radius (neg_le_self hradiusPos.le)
  let J := Set.projIcc 0 etaMax hetaMax.le
  let f : ℝ × ℝ → 𝕜 := fun z => factor (I z.2, J z.1)
  have hf : Continuous f := hrectangle.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)))
    (fun z => ⟨(I z.2).property, (J z.1).property⟩)
  have heq {x η : ℝ} (hx : x ∈ Set.Icc (-radius) radius) (hη : η ∈ Set.Icc 0 etaMax) :
      f (η, x) = factor (x, η) := by
    simp only [f, I, J, Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hη]
  have _hproj (η : ℝ) (hη : 0 < η) : IntervalIntegrable
      (fun x => (spectralKernel x η : 𝕜) * f (η, x)) volume (-radius) radius := by
    have hk : Continuous (fun x => (spectralKernel x η : 𝕜)) :=
      RCLike.continuous_ofReal.comp (continuous_spectralKernel_fixed_broadening η hη.ne')
    exact (hk.mul (hf.comp ((continuous_const (y := η)).prodMk continuous_id))).intervalIntegrable _ _
  have _hiProj : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun x => (spectralKernel x η : 𝕜) * f (id η, x)) volume (-radius) radius :=
    (show ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).mono _hproj
  have h := intervalIntegral.tendsto_integral_mul_of_concentration
    (𝓝[>] (0 : ℝ)) (-radius) radius 0 (neg_le_self hradiusPos.le)
    (fun η x => spectralKernel x η) Real.pi
    (eventually_mem_nhdsWithin.mono fun η hη =>
      ⟨continuous_spectralKernel_fixed_broadening η (ne_of_gt hη),
        fun x _ => spectralKernel_nonneg x η (le_of_lt hη)⟩)
    (tendsto_integral_spectralKernel_symmetric radius hradiusPos) ?_
    id 0 nhdsWithin_le_nhds f hf
  · rw [heq ⟨by linarith, hradiusPos.le⟩ ⟨le_rfl, hetaMax.le⟩] at h
    rw [RCLike.real_smul_eq_coe_mul]
    apply h.congr'
    refine (show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioo 0 etaMax from
      Ioo_mem_nhdsGT hetaMax).mono fun η hη => ?_
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (neg_le_self hradiusPos.le)] at hx
    exact congrArg ((spectralKernel x η : 𝕜) * ·) (heq hx ⟨hη.1.le, hη.2.le⟩)
  · intro δ hδ ε hε
    filter_upwards [Ioo_mem_nhdsGT (mul_pos hε (sq_pos_of_pos hδ))] with η hη
    have _hη : 0 < η := hη.1
    intro x _ hx
    rw [Real.dist_eq, sub_zero] at hx
    have hxsq : δ ^ 2 ≤ x ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg x)).2 hx
    rw [spectralKernel, ite_eq_right hη.1.ne']
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη.1) (sq_nonneg x))).2
    exact hη.2.le.trans (mul_le_mul_of_nonneg_left
      (hxsq.trans (le_add_of_nonneg_left (sq_nonneg η))) hε.le)

/-- Complex form retaining the ordinary complex-cast expressions at existing call sites. -/
theorem tendsto_integral_spectralKernel_mul
    (factor : ℝ × ℝ → ℂ) (radius : ℝ) (hradiusPos : 0 < radius)
    (hrectangle : ∃ etaMax : ℝ, 0 < etaMax ∧
      ContinuousOn factor (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax)) :
    have _hi := eventually_intervalIntegrable_spectralKernel_mul factor radius hradiusPos hrectangle
    Tendsto (fun η : ℝ => ∫ x in -radius..radius,
      (spectralKernel x η : ℂ) * factor (x, η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi • factor (0, 0))) := by
  intro _hi
  simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul]
    using tendsto_integral_spectralKernel_mul_rclike factor radius hradiusPos hrectangle

end Lorentzian
