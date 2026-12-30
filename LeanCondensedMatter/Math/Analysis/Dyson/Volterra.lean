import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.Math.Analysis.Dyson.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Volterra equation and uniqueness for bounded Dyson evolutions

This module exchanges the generic Dyson series with its Bochner interval integral and proves the
interaction-picture Volterra equation. The quantitative and continuity obligations are supplied
through the canonical bounded-interaction hypotheses on a compact nonnegative time interval.
Continuous solutions satisfy the right-derivative initial-value problem; a homogeneous Grönwall
estimate proves uniqueness on that interval.
-/

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A solution of the interaction-picture differential equation with unit initial value
satisfies the Volterra integral equation. This uses only the Banach-algebra structure and
continuity of the interaction; the endpoint can have either sign. -/
theorem eq_one_sub_integral_of_hasDerivAt {V U : ℝ → A}
    (hV : Continuous V) (lam : ℂ) (hzero : U 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt U (-(lam • (V t * U t))) t)
    (τ : ℝ) :
    U τ = 1 - lam • ∫ σ in (0 : ℝ)..τ, V σ * U σ := by
  have hU : Continuous U :=
    continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hf : Continuous (fun σ : ℝ => -(lam • (V σ * U σ))) :=
    (continuous_const.smul (hV.mul hU)).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => hderiv σ) (hf.intervalIntegrable 0 τ)
  rw [hzero, intervalIntegral.integral_neg, intervalIntegral.integral_smul] at hFTC
  calc
    U τ = 1 + (U τ - 1) := by abel
    _ = 1 + (-(lam • ∫ σ in (0 : ℝ)..τ, V σ * U σ)) := by rw [← hFTC]
    _ = _ := by abel

/-- The generic Volterra integrand series may be exchanged with the Bochner interval integral. -/
theorem hasSum_intervalIntegral_integrand_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum
      (fun n => ∫ σ in (0 : ℝ)..τ, lam • (V σ * (lam ^ n • coeff V n σ)))
      (∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hsub := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 β from ⟨le_rfl, hτ.1.trans hτ.2⟩) hτ
  let F (n : ℕ) (σ : ℝ) := lam • (V σ * (lam ^ n • coeff V n σ))
  have hc (n : ℕ) : ContinuousOn (F n) (uIcc 0 τ) :=
    (continuousOn_const.smul (hV.mul (continuousOn_const.smul
      (continuousOn_coeff hV (left_mem_Icc.mpr (hτ.1.trans hτ.2)) n)))).mono hsub
  have hi := hV.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (hτ.1.trans hτ.2)
  have hInt (n : ℕ) := (hc n).intervalIntegrable (μ := MeasureTheory.volume)
  have _hfin (s : Finset ℕ) : IntervalIntegrable (fun x => ∑ i ∈ s, F i x)
      MeasureTheory.volume 0 τ :=
    (continuousOn_finsetSum s fun i _ => hc i).intervalIntegrable
  have hIntU := ((hV.mul (continuousOn_evolution hOne hV lam)).mono hsub).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hscaled := hIntU.smul lam
  have hu := (hasSumUniformlyOn_evolution_of_bound hOne hM lam hi).tendstoUniformlyOn
  have hlim : TendstoUniformlyOn (fun s : Finset ℕ => fun σ => ∑ n ∈ s, F n σ)
      (fun σ => lam • (V σ * evolution V lam σ)) Filter.atTop (uIcc 0 τ) := by
    have hM0 := (norm_nonneg _).trans (hM τ hτ)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu
      (ε / (‖lam‖ * M + 1)) (by positivity)] with s hs
    intro σ hσ
    have hd := hs σ (hsub hσ)
    simp only [F, ← Finset.smul_sum, ← Finset.mul_sum, dist_eq_norm,
      ← smul_sub, ← mul_sub, norm_smul]
    rw [dist_eq_norm] at hd
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) ?_
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hM σ (hsub hσ)) (norm_nonneg lam)).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
      ((lt_div_iff₀' (by positivity)).mp hd)
  refine (hlim.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume)
    (Filter.Eventually.of_forall fun s => continuousOn_finsetSum s fun n _ => hc n)).congr' ?_
  exact Filter.Eventually.of_forall fun s =>
    intervalIntegral.integral_finsetSum (f := F) fun n _ => (hc n).intervalIntegrable

/-- Integrating the `n`th generic Volterra term gives the negative `(n+1)`st Dyson term. -/
theorem intervalIntegral_integrand (V : ℝ → A) (τ : ℝ) (lam : ℂ) (n : ℕ)
    (hv : Admissible V τ) :
    (∫ σ in (0 : ℝ)..τ, lam • (V σ * (lam ^ n • coeff V n σ))) =
      -(lam ^ (n + 1) • coeff V (n + 1) τ) := by
  have hi := hv.integrable_coeff n
  have hs := (hv.integrable.mul_continuousOn
    ((continuousOn_const (c := lam ^ n)).smul (hv.continuousOn_coeff n))).smul lam
  conv_rhs => rw [coeff_succ _ _ _ hv, smul_neg, neg_neg]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro σ _
  simp [pow_succ', smul_smul]

/-- The positive-order generic Dyson tail sums to the negative Volterra integral. -/
theorem hasSum_tail_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum (fun n => (lam ^ (n + 1) • coeff V (n + 1) τ))
      (- ∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ)) := by
  have hv := Admissible.of_continuousOn (τ := τ)
    (hV.mono (uIcc_subset_Icc ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ))
  have hi := hv.integrable.mul_continuousOn
    ((continuousOn_evolution hOne hV lam).mono (uIcc_subset_Icc ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ))
  have hs := hi.smul lam
  have _hterm (n : ℕ) : IntervalIntegrable (fun x => lam • (V x * (lam ^ n • coeff V n x)))
      MeasureTheory.volume 0 τ :=
    (hv.integrable.mul_continuousOn
      ((continuousOn_const (c := lam ^ n)).smul (hv.continuousOn_coeff n))).smul lam
  simpa only [neg_neg] using
    (HasSum.congr_fun
      (hasSum_intervalIntegral_integrand_of_continuousOn hOne hV hτ lam)
      (fun n => (intervalIntegral_integrand V τ lam n hv).symm)).neg

/-- The generic Dyson evolution solves the interaction-picture Volterra equation. -/
theorem evolution_eq_one_sub_integral_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    evolution V lam τ = 1 - lam • ∫ σ in (0 : ℝ)..τ, V σ * evolution V lam σ := by
  have hi := ((hV.mul (continuousOn_evolution hOne hV lam)).mono
    (uIcc_subset_Icc ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ)).intervalIntegrable (μ := MeasureTheory.volume)
  have hs := hi.smul lam
  have hfull := hasSum_evolution_of_continuousOn hOne hV lam hτ
  have hdecomp : HasSum (fun n : ℕ => lam ^ n • coeff V n τ)
      (lam ^ (0 : ℕ) • coeff V 0 τ +
        (- ∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ))) :=
    (hasSum_tail_of_continuousOn hOne hV hτ lam).zero_add
  have heq := hfull.unique hdecomp
  simpa [sub_eq_add_neg, intervalIntegral.integral_smul] using heq

end
end Dyson

namespace Dyson

open Set Filter
open scoped Topology

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A continuous solution of the Volterra equation satisfies the corresponding right-derivative
initial-value problem on the half-open interval. The fundamental theorem only needs the integrand
on the closed interval; no continuation past the upper endpoint is used. The generator is on the
left, as in [Nachtergaele–Sims–Young, Eq. (2.13)](https://arxiv.org/pdf/1810.02428#page=7). -/
theorem hasDerivWithinAt_of_volterra {V U : ℝ → A} {β τ : ℝ}
    (hV : ContinuousOn V (Icc 0 β)) (hτ : τ ∈ Ico (0 : ℝ) β) (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hEq : ∀ u ∈ Icc (0 : ℝ) β,
      U u = 1 - lam • ∫ σ in (0 : ℝ)..u, V σ * U σ) :
    HasDerivWithinAt U (-(lam • (V τ * U τ))) (Ici τ) τ := by
  have hi (u : ℝ) (hu : u ∈ Icc 0 β) :
      IntervalIntegrable (fun σ => V σ * U σ) MeasureTheory.volume 0 u :=
    ((hV.mul hU).mono (uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu)).intervalIntegrable
  let g : ℝ → A := fun σ => V σ * U σ
  have hg : ContinuousOn g (Icc 0 β) := hV.mul hU
  have ht : τ ∈ Icc 0 β := ⟨hτ.1, hτ.2.le⟩
  have : Fact (τ ∈ Icc 0 β) := ⟨ht⟩
  have hd : HasDerivWithinAt (fun u => ∫ σ in (0 : ℝ)..u, g σ) (g τ) (Icc 0 β) τ :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hi τ ht)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ ht)
  have hrhs : HasDerivWithinAt (fun u => 1 - lam • ∫ σ in (0 : ℝ)..u, g σ)
      (-(lam • g τ)) (Icc 0 β) τ := (hd.const_smul lam).const_sub 1
  apply (hrhs.congr_of_mem hEq ht).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio β, Iio_mem_nhds hτ.2, ?_⟩
  rintro x ⟨hxβ, hτx⟩
  exact ⟨hτ.1.trans hτx, hxβ.le⟩

/-- The bounded Dyson series satisfies its interaction-picture differential equation
on the right of each time strictly below the interval endpoint. -/
theorem hasDerivWithinAt_evolution_of_continuousOn {V : ℝ → A} {β t : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (ht : t ∈ Ico (0 : ℝ) β) (lam : ℂ) :
    HasDerivWithinAt (evolution V lam) (-(lam • (V t * evolution V lam t))) (Ici t) t :=
  hasDerivWithinAt_of_volterra hV ht lam
    (continuousOn_evolution hOne hV lam)
    (fun _ hs => evolution_eq_one_sub_integral_of_continuousOn hOne hV hs lam)

/-- Two continuous solutions of the same bounded Dyson–Volterra equation agree on `[0, β]`. -/
theorem eqOn_of_volterra {V U W : ℝ → A} {β : ℝ}
    (hVcont : ContinuousOn V (Icc 0 β))
    (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hW : ContinuousOn W (Icc (0 : ℝ) β))
    (hUEq : ∀ t ∈ Icc (0 : ℝ) β,
      U t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * U σ)
    (hWEq : ∀ t ∈ Icc (0 : ℝ) β,
      W t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * W σ) :
    EqOn U W (Icc (0 : ℝ) β) := by
  have hiU (t : ℝ) (ht : t ∈ Icc 0 β) :=
    ((hVcont.mul hU).mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
      (μ := MeasureTheory.volume)
  have hiW (t : ℝ) (ht : t ∈ Icc 0 β) :=
    ((hVcont.mul hW).mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
      (μ := MeasureTheory.volume)
  let G (s : ℝ) := ContinuousLinearMap.mul ℝ A (-(lam • V s))
  have hG : ContinuousOn G (Icc 0 β) :=
    (ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      ((continuousOn_const (c := lam)).smul hVcont).neg
  obtain ⟨K, hK⟩ := NormedSpace.exists_lipschitzWith_of_isCompact isCompact_Icc hG
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, ht.1.trans ht.2⟩
  exact ODE_solution_unique_of_mem_Icc_right (K := K)
    (v := fun s x => -(lam • (V s * x))) (s := fun _ => univ)
    (fun s hs => by
      have hl : LipschitzWith K (fun x => (-(lam • V s)) * x) := hK s (Ico_subset_Icc_self hs)
      simp only [neg_mul, smul_mul_assoc] at hl
      exact hl.lipschitzOnWith)
    hU (fun s hs => hasDerivWithinAt_of_volterra hVcont hs lam hU hUEq) (fun _ _ => mem_univ _)
    hW (fun s hs => hasDerivWithinAt_of_volterra hVcont hs lam hW hWEq) (fun _ _ => mem_univ _)
    (by rw [hUEq 0 h0, hWEq 0 h0]; simp) ht

/-- The generic Dyson evolution is the unique continuous solution of its bounded Volterra equation
on `[0, β]`. -/
theorem eqOn_evolution_of_volterra_of_continuousOn {V U : ℝ → A}
    {β : ℝ} (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β)) (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hUEq : ∀ t ∈ Icc (0 : ℝ) β,
      U t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * U σ) :
    EqOn U (fun t => evolution V lam t) (Icc (0 : ℝ) β) := by
  have hiU (t : ℝ) (ht : t ∈ Icc 0 β) :=
    ((hV.mul hU).mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
      (μ := MeasureTheory.volume)
  apply eqOn_of_volterra hV lam hU
    (continuousOn_evolution hOne hV lam) hUEq
  intro t ht
  exact evolution_eq_one_sub_integral_of_continuousOn hOne hV ht lam

/-- Reversing time reverses the generator sign and the integration limits. -/
theorem evolution_reflect (V : ℝ → A) (lam : ℂ) (t : ℝ) (hV : Continuous V) :
    evolution (fun r => -V (-r)) lam t = evolution V lam (-t) := by
  have hv := Admissible.of_continuousOn (τ := -t) hV.continuousOn
  exact tsum_congr fun n => congrArg ((lam ^ n) • ·) (coeff_reflect V n t hv)

/-- For continuous generators the series solves the ODE on the entire real line. -/
theorem hasDerivAt_evolution {V : ℝ → A} (hOne : ‖(1 : A)‖ ≤ 1)
    (hV : Continuous V) (lam : ℂ) (t : ℝ) :
    HasDerivAt (evolution V lam) (-(lam • (V t * evolution V lam t))) t := by
  let W (u : ℝ) := -V (-u)
  have hw : Continuous W := (hV.comp continuous_neg).neg
  have hc : Continuous (evolution V lam) := by
    apply continuous_iff_continuousAt.2
    intro x
    let b := |x| + 1
    have hp := continuousOn_evolution (β := b) hOne hV.continuousOn lam
    have hm : ContinuousOn (evolution V lam) (Icc (-b) 0) := by
      have h := (continuousOn_evolution (β := b) hOne hw.continuousOn lam).comp
        continuous_neg.continuousOn (show MapsTo (fun y : ℝ => -y) (Icc (-b) 0) (Icc 0 b) from
          fun y hy => ⟨neg_nonneg.mpr hy.2, by simpa using neg_le_neg hy.1⟩)
      simpa only [Function.comp_def, W, fun t => evolution_reflect V lam t hV, neg_neg] using h
    have h := hm.union_of_isClosed hp isClosed_Icc isClosed_Icc
    apply h.continuousAt
    have hx : -b < x ∧ x < b := abs_lt.mp (lt_add_one |x|)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (le_total u 0).imp (fun h => ⟨hu.1.le, h⟩) (fun h => ⟨h, hu.2.le⟩)
  have he (u : ℝ) : evolution V lam u =
      1 - lam • ∫ r in (0 : ℝ)..u, V r * evolution V lam r := by
    rcases le_total 0 u with hu | hu
    · exact evolution_eq_one_sub_integral_of_continuousOn hOne hV.continuousOn ⟨hu, le_rfl⟩ lam
    have hwc : Continuous (evolution W lam) := by
      rw [show evolution W lam = fun r => evolution V lam (-r) from
        funext fun r => evolution_reflect V lam r hV]
      exact hc.comp continuous_neg
    have _hint : IntervalIntegrable (fun σ => W σ * evolution W lam σ)
        MeasureTheory.volume 0 (-u) := (hw.mul hwc).intervalIntegrable _ _
    have h := evolution_eq_one_sub_integral_of_continuousOn hOne hw.continuousOn
      (show -u ∈ Icc (0 : ℝ) (-u) from ⟨neg_nonneg.mpr hu, le_rfl⟩) lam
    have hi := intervalIntegral.integral_comp_neg (a := 0) (b := -u)
      (fun r => V r * evolution V lam r)
    rw [neg_zero, neg_neg] at hi
    rw [intervalIntegral.integral_symm]
    simpa only [W, fun t => evolution_reflect V lam t hV, neg_neg, neg_mul, intervalIntegral.integral_neg, hi] using h
  have hd := (((hV.mul hc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul lam).const_sub (1 : A)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

/-- Propagation from s to t. The generator is -λ V, with chronological multiplication. -/
def propagator (V : ℝ → A) (lam : ℂ) (s t : ℝ) : A :=
  evolution (fun r => V (s + r)) lam (t - s)

@[simp] theorem propagator_self (V : ℝ → A) (lam : ℂ) (s : ℝ) :
    propagator V lam s s = 1 := by simp [propagator]

@[simp] theorem propagator_zero (V : ℝ → A) (lam : ℂ) :
    propagator V lam 0 = evolution V lam := by funext t; simp [propagator]

variable {V : ℝ → A}

/-- Shift the Dyson integral to an arbitrary initial time. -/
theorem propagator_eq_one_sub_integral {s t : ℝ} (hOne : ‖(1 : A)‖ ≤ 1)
    (hV : ContinuousOn V (Icc s t)) (ht : s ≤ t) (lam : ℂ) :
    propagator V lam s t = 1 - lam • ∫ u in s..t, V u * propagator V lam s u := by
  have hshift : Continuous (fun u : ℝ => s + u) := continuous_const.add continuous_id
  have hm : MapsTo (fun u => s + u) (Icc 0 (t - s)) (Icc s t) :=
    fun u hu => ⟨le_add_of_nonneg_right hu.1, le_sub_iff_add_le'.mp hu.2⟩
  have hcont := hV.comp hshift.continuousOn hm
  have he := continuousOn_evolution hOne hcont lam
  have hprod := (hcont.mul he).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (sub_nonneg.mpr ht)
  have hp : ContinuousOn (propagator V lam s) (Icc s t) :=
    he.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ hu => ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 s⟩)
  have hInt := (hV.mul hp).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht
  have _htrans : IntervalIntegrable (fun x => V (s + x) * propagator V lam s (s + x))
      MeasureTheory.volume 0 (t - s) := by
    simpa only [sub_self, Pi.mul_apply] using hInt.comp_add_left s
  have h := evolution_eq_one_sub_integral_of_continuousOn hOne
    (hV.comp hshift.continuousOn hm)
    (right_mem_Icc.mpr (sub_nonneg.mpr ht)) lam
  have _hends : IntervalIntegrable (fun x => V x * propagator V lam s x)
      MeasureTheory.volume (s + 0) (s + (t - s)) := by
    rw [add_zero, show s + (t - s) = t by abel]
    exact hInt
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := t - s)
    (fun u => V u * propagator V lam s u) s
  rw [add_zero, show s + (t - s) = t by abel] at hi
  rw [← hi]
  simpa only [propagator, Function.comp_def, add_sub_cancel_left] using h

/-- The propagator solves the initial value problem in its final time. -/
theorem hasDerivAt_propagator (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    HasDerivAt (propagator V lam s) (-(lam • (V t * propagator V lam s t))) t := by
  have hc : Continuous (fun r : ℝ => V (s + r)) := hV.comp ((continuous_const (y := s)).add continuous_id)
  have hd := hasDerivAt_evolution hOne hc lam (t - s)
  unfold propagator
  simpa only [Function.comp_def, show s + (t - s) = t by abel, one_smul] using!
    HasDerivAt.scomp t hd ((hasDerivAt_id' t).sub_const s)

/-- Uniqueness for a general initial observable or state in the algebra. -/
theorem eq_propagator_mul (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) {X : ℝ → A} (hX : ∀ t, HasDerivAt X (-(lam • (V t * X t))) t)
    (s t : ℝ) : X t = propagator V lam s t * X s := by
  let G (u : ℝ) := ContinuousLinearMap.mul ℝ A (-(lam • V u))
  have hg : Continuous G :=
    (ContinuousLinearMap.mul ℝ A).continuous.comp ((continuous_const (y := lam)).smul hV).neg
  have hx (u : ℝ) : HasDerivAt X (G u (X u)) u := by
    change HasDerivAt X ((-(lam • V u)) * X u) u
    rw [neg_mul, smul_mul_assoc]
    exact hX u
  let Y (u : ℝ) := propagator V lam s u * X s
  have hy (u : ℝ) : HasDerivAt Y (G u (Y u)) u := by
    change HasDerivAt Y ((-(lam • V u)) * (propagator V lam s u * X s)) u
    apply ((hasDerivAt_propagator hOne hV lam s u).mul_const (X s)).congr_deriv
    simp only [mul_assoc, neg_mul, smul_mul_assoc]
  exact congrFun (NormedSpace.eq_of_hasDerivAt_linear hg hx hy (s := s) (by simp [Y])) t

/-- Composition holds for all three times, including reversed intervals. -/
theorem propagator_mul (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (r s t : ℝ) :
    propagator V lam s t * propagator V lam r s = propagator V lam r t :=
  (eq_propagator_mul hOne hV lam (hasDerivAt_propagator hOne hV lam r) s t).symm

/-- Inverse propagation is propagation with the two endpoints exchanged. -/
theorem inverse_propagator (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    Ring.inverse (propagator V lam s t) = propagator V lam t s :=
  Ring.inverse_unit (⟨propagator V lam s t, propagator V lam t s,
    by rw [propagator_mul hOne hV, propagator_self],
    by rw [propagator_mul hOne hV, propagator_self]⟩ : Aˣ)

/-- Differentiation in the initial time acts on the right with opposite sign. -/
theorem hasDerivAt_propagator_start (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    HasDerivAt (fun u => propagator V lam u s) (lam • (propagator V lam t s * V t)) t := by
  let a : Aˣ := ⟨propagator V lam s t, propagator V lam t s,
    by rw [propagator_mul hOne hV, propagator_self],
    by rw [propagator_mul hOne hV, propagator_self]⟩
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) a).comp_hasDerivAt t
    (hasDerivAt_propagator hOne hV lam s t)
  rw [show (fun u => propagator V lam u s) = Ring.inverse ∘ propagator V lam s from
    funext fun u => (inverse_propagator hOne hV lam s u).symm]
  apply hd.congr_deriv
  change -(propagator V lam t s * (-(lam • (V t * propagator V lam s t))) *
    propagator V lam t s) = _
  rw [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc, propagator_mul hOne hV, propagator_self, mul_one]

/-- The Heisenberg equation transports the instantaneous commutator.
Choose λ = i for real time or λ = 1 for imaginary time. -/
theorem hasDerivAt_heisenberg (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (B : A) (s t : ℝ) :
    HasDerivAt (fun u => propagator V lam u s * B * propagator V lam s u)
      (lam • (propagator V lam t s * (V t * B - B * V t) * propagator V lam s t)) t := by
  apply (((hasDerivAt_propagator_start hOne hV lam s t).mul_const B).mul
    (hasDerivAt_propagator hOne hV lam s t)).congr_deriv
  simp only [mul_assoc, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    smul_add, smul_neg, sub_eq_add_neg]

/-- Factor a time-dependent reference evolution out of the full propagator.
The perturbation is conjugated at each time, without commutativity assumptions. -/
theorem propagator_add (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    {W : ℝ → A} (hW : Continuous W) (lam c : ℂ) (s t : ℝ) :
    propagator (fun u => propagator V lam u s * W u * propagator V lam s u) (lam * c) s t =
      propagator V lam t s * propagator (V + c • W) lam s t := by
  let I (u : ℝ) := propagator V lam u s * W u * propagator V lam s u
  let X (u : ℝ) := propagator V lam u s * propagator (V + c • W) lam s u
  have hc : Continuous I :=
    ((continuous_iff_continuousAt.2 fun u =>
      (hasDerivAt_propagator_start hOne hV lam s u).continuousAt).mul hW).mul
      (continuous_iff_continuousAt.2 fun u => (hasDerivAt_propagator hOne hV lam s u).continuousAt)
  have hcw : Continuous (c • W) := (continuous_const (y := c)).smul hW
  have hd (u : ℝ) : HasDerivAt X (-((lam * c) • (I u * X u))) u := by
    apply ((hasDerivAt_propagator_start hOne hV lam s u).mul
      (hasDerivAt_propagator hOne (hV.add hcw) lam s u)).congr_deriv
    have he : I u * X u = propagator V lam u s * W u * propagator (V + c • W) lam s u := by
      unfold I X
      rw [mul_assoc (propagator V lam u s * W u), ← mul_assoc (propagator V lam s u),
        propagator_mul hOne hV, propagator_self, one_mul]
    rw [he, Pi.add_apply, Pi.smul_apply]
    simp only [add_mul, mul_add, mul_neg, mul_smul_comm, smul_mul_assoc, mul_assoc,
      smul_add, mul_smul]
    abel
  simpa only [X, propagator_self, mul_one] using
    (eq_propagator_mul hOne hc (lam * c) hd s t).symm

end
end Dyson
