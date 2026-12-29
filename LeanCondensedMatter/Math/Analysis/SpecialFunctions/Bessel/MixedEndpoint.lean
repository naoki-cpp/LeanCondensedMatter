import Mathlib.Order.Filter.Curry
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.PairEstimate
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.ResolventTail

set_option linter.style.header false

/-!
# The mixed principal-value endpoint

Split symmetrically about the pole. The centered difference controls the inner
interval uniformly in the radius, and the two outer intervals are small by an
oscillatory estimate uniform in the momentum cutoff.
-/

namespace BesselRadialMoments
noncomputable section
open MeasureTheory Filter
open scoped Topology

private theorem integral_away {f : ℝ → ℂ} (hf : Continuous f)
    {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ)
    (h : ∀ x ∈ Set.Icc a b, δ ≤ |1 - x|) (s : ℝ)
    (hs : ∀ x ∈ Set.Icc a b, 0 < s * (1 - x ^ 2)) :
    (∫ x in a..b, shellRemainder f x) =
      (∫ x in a..b, radialResolventWeight x * f x) +
        ((Real.log (s * (1 - b ^ 2)) : ℂ) - Real.log (s * (1 - a ^ 2))) / 2 * f 1 := by
  have hn := away_ne ha hd h
  have hw := continuousOn_radialResolventWeight hn
  have hi := hw.intervalIntegrable_of_Icc hab (μ := volume)
  have he : (∫ x in a..b, radialResolventWeight x) =
      (Real.log (s * (1 - a ^ 2)) - (Real.log (s * (1 - b ^ 2)) : ℂ)) / 2 := by
    have ht (x : ℝ) (hx : x ∈ Set.uIcc a b) :
        HasDerivAt (fun t => -(Real.log (s * (1 - t ^ 2)) : ℂ) / 2) (radialResolventWeight x) x := by
      rw [Set.uIcc_of_le hab] at hx
      have hs' : s ≠ 0 := left_ne_zero_of_mul (hs x hx).ne'
      have hx' := hn x hx
      have hc : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx'
      have _hp := (hs x hx).ne'
      have harg := (((hasDerivAt_id' x).pow 2).const_sub 1).const_mul s
      apply (((harg.log (hs x hx).ne').ofReal_comp).neg.div_const
        (2 : ℂ)).congr_deriv
      simp only [radialResolventWeight_eq hc, Pi.pow_apply, mul_div_mul_left _ _ hs']
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ht hi]
    ring
  have hr : (∫ x in a..b, shellRemainder f x) =
      ∫ x in a..b, radialResolventWeight x * f x - radialResolventWeight x * f 1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hv : x ≠ 1 := by
      intro he'
      exact hn x hx (by simp [he'])
    rw [shellRemainder_eq _ (ha.trans hx.1) hv]
    change _ = radialResolventWeight x * f x - radialResolventWeight x * f 1
    have hc : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn x hx
    rw [radialResolventWeight_eq hc]
    ring
  rw [hr, intervalIntegral.integral_sub (f := fun x => radialResolventWeight x * f x)
    ((hw.mul hf.continuousOn).intervalIntegrable_of_Icc hab) (hi.mul_const _),
    intervalIntegral.integral_mul_const, he]
  ring

private theorem radialPV_split {f : ℝ → ℂ} (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    {L δ : ℝ} (hL : 2 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    radialPV L f =
      (∫ x in (0 : ℝ)..1-δ, radialResolventWeight x * f x) +
      (∫ x in 1+δ..L, radialResolventWeight x * f x) +
      (∫ x in 1-δ..1+δ, shellRemainder f x) +
      ((Real.log ((2 - δ) / (2 + δ)) : ℂ) / 2 * f 1) := by
  have hl : ∀ x ∈ Set.Icc 0 (1-δ), δ ≤ |1-x| :=
    fun x hx => le_trans (by linarith [hx.2]) (le_abs_self _)
  have hr : ∀ x ∈ Set.Icc (1+δ) L, δ ≤ |1-x| :=
    fun x hx => le_trans (by linarith [hx.1]) (neg_le_abs _)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    intervalIntegrable_shellRemainder hf hf' ha hb
  have he : Real.log ((2 - δ) / (2 + δ)) =
      Real.log (1 - (1-δ)^2) - Real.log (-(1 - (1+δ)^2)) := by
    rw [show 1 - (1-δ)^2 = δ * (2-δ) by ring, show -(1 - (1+δ)^2) = δ * (2+δ) by ring,
      Real.log_mul hd.ne' (by linarith), Real.log_mul hd.ne' (by linarith),
      Real.log_div (by linarith) (by linarith)]
    ring
  rw [radialPV, ← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1-δ) le_rfl (by linarith)) (hi _ L (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi (1-δ) (1+δ) (by linarith) (by linarith)) (hi _ L (by linarith) (by linarith)),
    integral_away hf le_rfl (by linarith) hd hl 1 (by
      intro x hx
      nlinarith [hx.1, hx.2]),
    integral_away hf (by linarith) (by linarith) hd hr (-1) (by
      intro x hx
      nlinarith [hx.1]), he]
  simp only [one_mul, neg_one_mul, show -(1 - L^2) = L^2 - 1 by ring]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.log_one,
    Complex.ofReal_zero, Complex.ofReal_sub]
  ring

private theorem norm_center {f : ℝ → ℂ} {K u : ℝ} (hK : 0 < K)
    (hb : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → ‖f x‖ ≤ K)
    (hu : 0 < u) (hu' : u ≤ 1 / 2) (hd : ‖f (1 + u) - f (1 - u)‖ ≤ K * u) :
    ‖shellRemainder f (1-u) + shellRemainder f (1+u)‖ ≤ 3 * K := by
  have hminus : 0 < 2 - u := by linarith
  have hplus : 0 < 2 + u := by positivity
  have _hl : 1 - ((1-u : ℝ) : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1 - (1-u)^2 ≠ 0 by nlinarith)
  have _hr : 1 - ((1+u : ℝ) : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1 - (1+u)^2 ≠ 0 by nlinarith)
  have he : shellRemainder f (1-u) + shellRemainder f (1+u) =
      -(f (1+u) - f (1-u)) / (2 * (u : ℂ)) -
        (f (1-u) - f 1) / (2 * ((2-u : ℝ) : ℂ)) -
        (f (1+u) - f 1) / (2 * ((2+u : ℝ) : ℂ)) := by
    rw [shellRemainder_eq _ (by linarith : 0 ≤ 1-u) (by linarith),
      shellRemainder_eq _ (by linarith : 0 ≤ 1+u) (by linarith),
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      show 1 - (1-u)^2 = u * (2-u) by ring, show 1 - (1+u)^2 = -(u * (2+u)) by ring,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]
    have h₁ := Complex.ofReal_ne_zero.mpr hu.ne'
    have h₂ := Complex.ofReal_ne_zero.mpr (show 2-u ≠ 0 by linarith)
    have h₃ := Complex.ofReal_ne_zero.mpr (show 2+u ≠ 0 by linarith)
    push_cast at h₂ h₃ ⊢
    field_simp
    ring
  have hv (x : ℝ) (hx : 1 / 2 ≤ x) (hx' : x ≤ 2) : ‖f x - f 1‖ ≤ 2 * K := by
    refine (norm_sub_le _ _).trans ?_
    linarith [hb x hx hx', hb 1 (by norm_num) (by norm_num)]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_real, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (show 0 ≤ 2-u by linarith),
    Real.norm_of_nonneg (show 0 ≤ 2+u by linarith)]
  have h₁ : ‖f (1+u) - f (1-u)‖ / (2*u) ≤ K :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have h₂ : ‖f (1-u) - f 1‖ / (2*(2-u)) ≤ K :=
    (div_le_iff₀ (by linarith : 0 < 2*(2-u))).2 (by
      nlinarith [hv (1-u) (by linarith) (by linarith)])
  have h₃ : ‖f (1+u) - f 1‖ / (2*(2+u)) ≤ K :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith [hv (1+u) (by linarith) (by linarith)])
  linarith

private theorem center_bound {f : ℝ → ℂ} (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    {K δ : ℝ} (hK : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hb : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → ‖f x‖ ≤ K)
    (hc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → ‖f (1+u) - f (1-u)‖ ≤ K * u) :
    ‖∫ x in 1-δ..1+δ, shellRemainder f x‖ ≤ 3 * K * δ := by
  have hi := continuousOn_shellRemainder hf hf'
  have hl : IntervalIntegrable (fun x => shellRemainder f (1-x)) volume 0 δ :=
    (hi.comp (continuous_const.sub continuous_id).continuousOn
      (show Set.MapsTo (fun x => 1-x) (Set.Icc 0 δ) (Set.Ici 0) from
        fun x hx => show 0 ≤ 1-x by linarith [hx.2])).intervalIntegrable_of_Icc hd.le
  have hr : IntervalIntegrable (fun x => shellRemainder f (1+x)) volume 0 δ :=
    (hi.comp (continuous_const.add continuous_id).continuousOn
      (show Set.MapsTo (fun x => 1+x) (Set.Icc 0 δ) (Set.Ici 0) from
        fun x hx => show 0 ≤ 1+x by linarith [hx.1])).intervalIntegrable_of_Icc hd.le
  have he : (∫ x in (0 : ℝ)..δ, shellRemainder f (1-x) + shellRemainder f (1+x)) =
      ∫ x in 1-δ..1+δ, shellRemainder f x := by
    rw [intervalIntegral.integral_add hl hr, intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_comp_add_left, sub_zero, add_zero,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_shellRemainder hf hf' (by linarith) (by norm_num))
        (intervalIntegrable_shellRemainder hf hf' (by norm_num) (by linarith))]
  rw [← he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3*K) ?_).trans ?_
  · rw [Set.uIoc_of_le hd.le]
    intro u hu
    exact norm_center hK hb hu.1 (hu.2.trans hd') (hc u hu.1.le (hu.2.trans hd'))
  · rw [sub_zero, abs_of_pos hd]


private theorem tendsto_boundary :
    Tendsto (fun q : ℝ × ℝ => besselPair q.1 1 * radialPV q.2 (besselPair q.1))
      (atTop.curry atTop) (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := exists_besselPair_bound
  let B (δ : ℝ) := K * (3 * K * δ + |Real.log (2 - δ) - Real.log (2 + δ)| / 2 * K)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt B 0 := by
      unfold B
      fun_prop (disch := norm_num)
    have he : B 0 = 0 := by norm_num [B]
    have hu : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) := hc.continuousWithinAt
    rwa [he] at hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδε, hd, hd'⟩ := ((hB.eventually (gt_mem_nhds hε)).and
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 / 2 from
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < δ at hd
  have hmδ : 0 < 2 - δ := by linarith
  have hpδ : 0 < 2 + δ := by positivity
  let C := 10 * (1 / δ) + 2
  have he : Tendsto (fun s => K * (2 * (besselPairCoefficientNorm s * C)) + B δ) atTop (𝓝 (B δ)) := by
    simpa using ((((tendsto_besselPairCoefficientNorm.mul_const C).const_mul 2).const_mul K).add_const (B δ))
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (4 : ℝ), he.eventually (gt_mem_nhds hδε)] with s hs hs'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
  obtain ⟨hb, hc⟩ := h s hs
  have hf := continuous_besselPair_right s
  have hf' := (hasDerivAt_besselPair s 1).differentiableAt
  have hl := norm_integral_besselPair_away s 0 (1-δ) δ (by linarith) (by linarith) le_rfl hd
    (fun x hx => le_trans (by linarith [hx.2]) (le_abs_self _))
  have hr := norm_integral_besselPair_away s (1+δ) L δ (by linarith) (by linarith)
    (by linarith) hd (fun x hx => le_trans (by linarith [hx.1]) (neg_le_abs _))
  have hm := center_bound hf hf' hK hd hd' hb hc
  have h1 := hb 1 (by norm_num) (by norm_num)
  have hlog : ‖(Real.log ((2 - δ) / (2 + δ)) : ℂ) / 2 * besselPair s 1‖ ≤
      |Real.log ((2 - δ) / (2 + δ))| / 2 * K := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [dist_zero_right, norm_mul, radialPV_split hf hf' hL hd hd']
  apply lt_of_le_of_lt _ hs'
  refine (mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hl hr)) hm))
    hlog)) (norm_nonneg _) hK.le).trans ?_
  unfold B C
  rw [Real.log_div hmδ.ne' hpδ.ne']
  apply le_of_eq
  ring

/-- The mixed radial moment vanishes when the momentum cutoff goes to infinity
at fixed radius, followed by the large-radius limit. -/
theorem tendsto_integral_mixedBesselKernel_pv :
    Tendsto (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, radialPV q.2 (mixedBesselKernel s))
      (atTop.curry atTop) (𝓝 0) := by
  let F (q : ℝ × ℝ) := ∫ s in (0 : ℝ)..q.1,
    besselPair s 1 * Complex.besselJ 1 s * (q.2 * Complex.besselJ 1 (↑(q.2 * s) : ℂ))
  have h : Tendsto F (atTop.curry atTop) (𝓝 0) := by
    rw [tendsto_def]
    intro S hS
    rw [mem_curry_iff]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact tendsto_integral_besselPair_remainder R hR hS
  have he := tendsto_boundary.add h
  rw [add_zero] at he
  apply he.congr'
  rw [EventuallyEq, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  exact (integral_mixedBesselKernel_pv L R hL hR).symm

end
end BesselRadialMoments
