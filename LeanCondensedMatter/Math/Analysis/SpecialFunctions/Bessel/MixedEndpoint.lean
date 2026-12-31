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

private theorem integral_away {f : ℝ → ℂ} (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ)
    (h : ∀ x ∈ Set.Icc a b, δ ≤ |1 - x|) (s : ℝ)
    (hs : ∀ x ∈ Set.Icc a b, 0 < s * (1 - x ^ 2)) :
    have _ha := hs a ⟨le_rfl, hab⟩
    have _hb := hs b ⟨hab, le_rfl⟩
    (∫ x in a..b, shellRemainder f x) =
      (∫ x in a..b, radialResolventWeight x * f x) +
        ((Real.log (s * (1 - b ^ 2)) : ℂ) - Real.log (s * (1 - a ^ 2))) / 2 * f 1 := by
  intro _ha _hb
  have _hi := intervalIntegrable_shellRemainder hf hf' ha (ha.trans hab)
  have hn := away_ne ha hd h
  have hw := continuousOn_radialResolventWeight hn
  have hi := hw.intervalIntegrable_of_Icc hab (μ := volume)
  have hi' := (hw.mul hf.continuousOn).intervalIntegrable_of_Icc hab (μ := volume)
  have he : (∫ x in a..b, radialResolventWeight x) =
      (Real.log (s * (1 - a ^ 2)) - (Real.log (s * (1 - b ^ 2)) : ℂ)) / 2 := by
    -- Extend the positive logarithm argument away from the interval without
    -- changing it on any neighborhood of a point used in the FTC.
    have hcarg : Continuous fun t : ℝ => s * (1 - t ^ 2) := by fun_prop
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
      hcarg.continuousOn
    let ε := s * (1 - m ^ 2) / 2
    have hε : 0 < ε := half_pos (hs m hm)
    have hlt (x : ℝ) (hx : x ∈ Set.Icc a b) : ε < s * (1 - x ^ 2) :=
      (half_lt_self (hs m hm)).trans_le (hmin hx)
    let A (t : ℝ) := max ε (s * (1 - t ^ 2))
    have hA (x : ℝ) : 0 < A x := hε.trans_le (le_max_left _ _)
    have heq (x : ℝ) (hx : x ∈ Set.Icc a b) : A x = s * (1 - x ^ 2) :=
      max_eq_right (hlt x hx).le
    have ht (x : ℝ) (hx : x ∈ Set.uIcc a b) :
        HasDerivAt (fun t => -(Real.log (A t) : ℂ) / 2) (radialResolventWeight x) x := by
      rw [Set.uIcc_of_le hab] at hx
      have hs' : s ≠ 0 := left_ne_zero_of_mul (hs x hx).ne'
      have hx' := hn x hx
      have hc : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx'
      have _hp := (hs x hx).ne'
      have harg := (((hasDerivAt_id' x).pow 2).const_sub 1).const_mul s
      have hdA := harg.congr_of_eventuallyEq (f₁ := A) (by
        filter_upwards [hcarg.continuousAt.eventually (Ioi_mem_nhds (hlt x hx))] with t ht
        exact max_eq_right (le_of_lt ht))
      apply (((hdA.log (hA x).ne').ofReal_comp).neg.div_const
        (2 : ℂ)).congr_deriv
      simp only [radialResolventWeight_eq hc, heq x hx, mul_div_mul_left _ _ hs']
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ht hi,
      heq b ⟨hab, le_rfl⟩, heq a ⟨le_rfl, hab⟩]
    ring
  have hr : (∫ x in a..b, shellRemainder f x) =
      ∫ x in a..b, radialResolventWeight x * f x - radialResolventWeight x * f 1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hv : x ≠ 1 := by
      intro he'
      exact hn x hx (by simp [he'])
    have hc : 1 - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn x hx
    rw [shellRemainder_eq _ (ha.trans hx.1) hv]
    change _ = radialResolventWeight x * f x - radialResolventWeight x * f 1
    rw [radialResolventWeight_eq hc]
    field_simp
  rw [hr, intervalIntegral.integral_sub (f := fun x => radialResolventWeight x * f x)
    hi' (hi.mul_const _),
    intervalIntegral.integral_mul_const, he]
  ring

private theorem radialPV_split {f : ℝ → ℂ} (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    {L δ : ℝ} (hL : 2 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    have _hratio : 0 < (2 - δ) / (2 + δ) := div_pos (by linarith) (by positivity)
    radialPV L f (by linarith)
      (intervalIntegrable_shellRemainder hf hf' le_rfl (by linarith)) =
      (∫ x in (0 : ℝ)..1-δ, radialResolventWeight x * f x) +
      (∫ x in 1+δ..L, radialResolventWeight x * f x) +
      (∫ x in 1-δ..1+δ, shellRemainder f x) +
      ((Real.log ((2 - δ) / (2 + δ)) : ℂ) / 2 * f 1) := by
  intro _hratio
  have hl : ∀ x ∈ Set.Icc 0 (1-δ), δ ≤ |1-x| :=
    fun x hx => le_trans (by linarith [hx.2]) (le_abs_self _)
  have hr : ∀ x ∈ Set.Icc (1+δ) L, δ ≤ |1-x| :=
    fun x hx => le_trans (by linarith [hx.1]) (neg_le_abs _)
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    intervalIntegrable_shellRemainder hf hf' ha hb
  have _hil := ((continuousOn_radialResolventWeight (away_ne le_rfl hd hl)).mul
    hf.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have _hir := ((continuousOn_radialResolventWeight (away_ne (by linarith) hd hr)).mul
    hf.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have hleft := hi 0 (1-δ) le_rfl (by linarith)
  have hrest := hi (1-δ) L (by linarith) (by linarith)
  have hcenter := hi (1-δ) (1+δ) (by linarith) (by linarith)
  have hright := hi (1+δ) L (by linarith) (by linarith)
  have _hlog : 0 < L ^ 2 - 1 := by nlinarith
  have _hminus : 0 < 2 - δ := by linarith
  have _hplus : 0 < 2 + δ := by positivity
  have _hml : 0 < δ * (2 - δ) := mul_pos hd (by linarith)
  have _hmr : 0 < δ * (2 + δ) := by positivity
  have _hl : 0 < 1 - (1 - δ)^2 := by nlinarith
  have _hleftEnd : 0 < 1 * (1 - (1 - δ)^2) := by nlinarith
  have _hrightEnd : 0 < -1 * (1 - (1 + δ)^2) := by nlinarith
  have _hfar : 0 < -1 * (1 - L^2) := by nlinarith
  have _hfarNeg : 0 < -(1 - L^2) := by nlinarith
  have _hr : 0 < -(1 - (1 + δ)^2) := by nlinarith
  have he : Real.log ((2 - δ) / (2 + δ)) =
      Real.log (1 - (1-δ)^2) - Real.log (-(1 - (1+δ)^2)) := by
    rw [show 1 - (1-δ)^2 = δ * (2-δ) by ring, show -(1 - (1+δ)^2) = δ * (2+δ) by ring,
      Real.log_mul hd.ne' (by linarith), Real.log_mul hd.ne' (by linarith),
      Real.log_div (by linarith) (by linarith)]
    ring
  rw [radialPV, ← intervalIntegral.integral_add_adjacent_intervals
    hleft hrest, ← intervalIntegral.integral_add_adjacent_intervals hcenter hright,
    integral_away hf hf' le_rfl (by linarith) hd hl 1 (by
      intro x hx
      nlinarith [hx.1, hx.2]),
    integral_away hf hf' (by linarith) (by linarith) hd hr (-1) (by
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
    have h₁ := Complex.ofReal_ne_zero.mpr hu.ne'
    have h₂ : (2 : ℂ) - u ≠ 0 := by exact_mod_cast hminus.ne'
    have h₃ : (2 : ℂ) + u ≠ 0 := by exact_mod_cast hplus.ne'
    have _hleft := mul_ne_zero h₁ h₂
    have _hright := neg_ne_zero.mpr (mul_ne_zero h₁ h₃)
    rw [shellRemainder_eq _ (by linarith : 0 ≤ 1-u) (by linarith),
      shellRemainder_eq _ (by linarith : 0 ≤ 1+u) (by linarith),
      show 1 - ((1-u : ℝ) : ℂ)^2 = (u : ℂ) * ((2-u : ℝ) : ℂ) by push_cast; ring,
      show 1 - ((1+u : ℝ) : ℂ)^2 = -((u : ℂ) * ((2+u : ℝ) : ℂ)) by push_cast; ring]
    push_cast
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
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans (by linarith)

private theorem center_bound {f : ℝ → ℂ} (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    {K δ : ℝ} (hK : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (hb : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → ‖f x‖ ≤ K)
    (hc : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → ‖f (1+u) - f (1-u)‖ ≤ K * u) :
    ‖∫ x in 1-δ..1+δ, shellRemainder f x‖ ≤ 3 * K * δ := by
  have _hi := intervalIntegrable_shellRemainder hf hf'
    (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+δ by linarith)
  have hi := continuousOn_shellRemainder hf hf'
  have hl : IntervalIntegrable (fun x => shellRemainder f (1-x)) volume 0 δ :=
    (hi.comp (continuous_const.sub continuous_id).continuousOn
      (show Set.MapsTo (fun x => 1-x) (Set.Icc 0 δ) (Set.Ici 0) from
        fun x hx => show 0 ≤ 1-x by linarith [hx.2])).intervalIntegrable_of_Icc hd.le
  have hr : IntervalIntegrable (fun x => shellRemainder f (1+x)) volume 0 δ :=
    (hi.comp (continuous_const.add continuous_id).continuousOn
      (show Set.MapsTo (fun x => 1+x) (Set.Icc 0 δ) (Set.Ici 0) from
        fun x hx => show 0 ≤ 1+x by linarith [hx.1])).intervalIntegrable_of_Icc hd.le
  have _him := intervalIntegrable_shellRemainder hf hf'
    (show 0 ≤ 1-δ by linarith) (show 0 ≤ (1 : ℝ)-0 by norm_num)
  have _hip := intervalIntegrable_shellRemainder hf hf'
    (show 0 ≤ (1 : ℝ)+0 by norm_num) (show 0 ≤ 1+δ by linarith)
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


/-- A cofinal choice of cutoffs that always contains the unit shell. -/
theorem one_lt_shellCutoff (L : ℝ) : 1 < max 2 L :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem tendsto_boundary :
    Tendsto (fun q : ℝ × ℝ => besselPair q.1 1 * radialPV (max 2 q.2) (besselPair q.1)
      (one_lt_shellCutoff q.2) (intervalIntegrable_shellPair q.1 (one_lt_shellCutoff q.2)))
      (atTop.curry atTop) (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := exists_besselPair_bound
  have _hm (δ : ℝ) : 0 < 2 - min |δ| (1 / 2) := by
    linarith [min_le_right |δ| (1 / 2)]
  have _hp (δ : ℝ) : 0 < 2 + min |δ| (1 / 2) := by positivity
  let B (δ : ℝ) := K * (3 * K * δ +
    |Real.log (2 - min |δ| (1 / 2)) - Real.log (2 + min |δ| (1 / 2))| / 2 * K)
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
  have _hil : IntervalIntegrable (fun x => radialResolventWeight x * besselPair s x)
      volume 0 (1 - δ) :=
    ((continuousOn_radialResolventWeight (away_ne le_rfl hd
      (fun x hx => le_trans (by linarith [hx.2]) (le_abs_self _)))).mul
        hf.continuousOn).intervalIntegrable_of_Icc (by linarith)
  have _hir : IntervalIntegrable (fun x => radialResolventWeight x * besselPair s x)
      volume (1 + δ) L :=
    ((continuousOn_radialResolventWeight (away_ne (by linarith) hd
      (fun x hx => le_trans (by linarith [hx.1]) (neg_le_abs _)))).mul
        hf.continuousOn).intervalIntegrable_of_Icc (by linarith)
  have hl := norm_integral_besselPair_away s 0 (1-δ) δ (by linarith) (by linarith) le_rfl hd
    (fun x hx => le_trans (by linarith [hx.2]) (le_abs_self _))
  have hr := norm_integral_besselPair_away s (1+δ) L δ (by linarith) (by linarith)
    (by linarith) hd (fun x hx => le_trans (by linarith [hx.1]) (neg_le_abs _))
  have _hirMax : IntervalIntegrable (fun x => radialResolventWeight x * besselPair s x)
      volume (1 + δ) (max 2 L) := by rwa [max_eq_right hL]
  have _hic := intervalIntegrable_shellRemainder hf hf'
    (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+δ by linarith)
  have _hlog := div_pos hmδ hpδ
  have hm := center_bound hf hf' hK hd hd' hb hc
  have h1 := hb 1 (by norm_num) (by norm_num)
  have hlog : ‖(Real.log ((2 - δ) / (2 + δ)) : ℂ) / 2 * besselPair s 1‖ ≤
      |Real.log ((2 - δ) / (2 + δ))| / 2 * K := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [dist_zero_right, norm_mul, radialPV_split hf hf' (le_max_left _ _) hd hd',
    max_eq_right hL]
  apply lt_of_le_of_lt _ hs'
  refine (mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hl hr)) hm))
    hlog)) (norm_nonneg _) hK.le).trans ?_
  unfold B C
  have hδ : min |δ| (1 / 2) = δ := by rw [abs_of_pos hd, min_eq_left hd']
  rw [Real.log_div hmδ.ne' hpδ.ne', hδ]
  apply le_of_eq
  ring

/-- The mixed radial moment vanishes when the momentum cutoff goes to infinity
at fixed radius, followed by the large-radius limit. -/
theorem tendsto_integral_mixedBesselKernel_pv :
    Tendsto (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, radialPV (max 2 q.2)
      (mixedBesselKernel s) (one_lt_shellCutoff q.2)
      (intervalIntegrable_shellMixed s (one_lt_shellCutoff q.2)))
      (atTop.curry atTop) (𝓝 0) := by
  have _hi (q : ℝ × ℝ) := intervalIntegrable_radialPV_mixed (max 2 q.2) q.1
    (one_lt_shellCutoff q.2)
  have _hr (q : ℝ × ℝ) := intervalIntegrable_besselPair_remainder q.2 q.1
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
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
  dsimp only [F]
  rw [integral_mixedBesselKernel_pv (max 2 L) R (one_lt_shellCutoff L) hR]
  simp only [max_eq_right hL]

end
end BesselRadialMoments
