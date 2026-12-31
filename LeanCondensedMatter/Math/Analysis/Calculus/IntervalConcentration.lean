import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Concentration of positive densities on a compact interval

The total mass need only converge; the continuous test function can vary along a
parameter trajectory. The same proof works over real or complex scalars.
No specific line shape or pole prescription is assumed.
-/

namespace intervalIntegral

open Filter MeasureTheory
open scoped Interval Topology

/-- Positive densities with known total mass and uniform vanishing away from one point
extract the value of a jointly continuous test function there. The parameter of the
test function may run on a different, converging trajectory of the same filter. -/
theorem tendsto_integral_mul_of_concentration
    {ι X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜] (l : Filter ι) (a b x₀ : ℝ) (hab : a ≤ b)
    (ρ : ι → ℝ → ℝ) (mass : ℝ)
    (hρ : ∀ᶠ q in l, Continuous (ρ q) ∧ ∀ x ∈ Set.Icc a b, 0 ≤ ρ q x)
    (hmass : Tendsto (fun q => ∫ x in a..b, ρ q x) l (nhds mass))
    (hoff : ∀ δ > 0, ∀ ε > 0, ∀ᶠ q in l, ∀ x ∈ Set.Icc a b, δ ≤ dist x x₀ → ρ q x ≤ ε)
    (u : ι → X) (u₀ : X) (hu : Tendsto u l (nhds u₀))
    (f : X × ℝ → 𝕜) (hf : Continuous f) :
    Tendsto (fun q => ∫ x in a..b, (ρ q x : 𝕜) * f (u q, x)) l
      (nhds ((mass : 𝕜) * f (u₀, x₀))) := by
  let F := f (u₀, x₀)
  let e (q : ι) (x : ℝ) := (ρ q x : 𝕜) * (f (u q, x) - F)
  have _hρi : ∀ᶠ q in l, IntervalIntegrable (ρ q) volume a b :=
    hρ.mono fun _ hq => hq.1.intervalIntegrable a b
  have _he : ∀ᶠ q in l, IntervalIntegrable (e q) volume a b := by
    filter_upwards [hρ] with q hq
    have h1 : Continuous fun x : ℝ => (ρ q x : 𝕜) := RCLike.continuous_ofReal.comp hq.1
    have h2 : Continuous fun x : ℝ => f (u q,x) := by fun_prop
    exact (h1.mul (h2.sub continuous_const)).intervalIntegrable a b
  have hε₀ : Tendsto (fun q => ∫ x in a..b, e q x) l (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let D := |mass| + (b-a) + 1
    have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg mass]
    let τ := ε / (2*D)
    have hτ : 0 < τ := by dsimp [τ]; positivity
    let g (z : X × ℝ) := ‖f z - F‖
    have hg : Continuous g := (hf.sub continuous_const).norm
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := a) (b := b)).image (show Continuous fun x : ℝ => g (u₀,x) by fun_prop)).bddAbove
    let C := max B 0 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hglobal : ∀ᶠ q in l, ∀ x ∈ Set.Icc a b, g (u q,x) < C := by
      refine hu.eventually (p := fun z => ∀ x ∈ Set.Icc a b, g (z,x) < C) ?_
      apply isCompact_Icc.eventually_forall_of_forall_eventually (P := fun z x => g (z,x) < C)
      intro x hx
      have hb : g (u₀,x) ≤ B := hB ⟨x,hx,rfl⟩
      have hc : g (u₀,x) < C := (hb.trans (le_max_left B 0)).trans_lt (lt_add_one _)
      exact (hg.continuousAt (x := (u₀,x))).eventually (Iio_mem_nhds hc)
    have hval : g (u₀,x₀) < τ := by simpa only [g, F, sub_self, norm_zero] using hτ
    have hlocal : ∀ᶠ z : X × ℝ in nhds (u₀,x₀), g z < τ :=
      (hg.continuousAt (x := (u₀,x₀))).eventually (Iio_mem_nhds hval)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hlocal
    obtain ⟨U,hU,S,hS,hUS⟩ := hlocal
    obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.mp hS
    have hM : ∀ᶠ q in l, (∫ x in a..b, ρ q x) < |mass| + 1 :=
      hmass.eventually (Iio_mem_nhds ((le_abs_self mass).trans_lt (lt_add_one _)))
    refine hM.mp ?_
    filter_upwards [hρ, hglobal, hu hU, hoff δ hδ (τ/C) (div_pos hτ hC)] with q hq hG hUq hfar
    have _hi := hq.1.intervalIntegrable (μ := volume) a b
    intro hMq
    rw [dist_zero_right]
    have hd (x : ℝ) (hx : x ∈ Set.Ioc a b) : ‖e q x‖ ≤ τ * ρ q x + τ := by
      have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
      have hρx := hq.2 x hx'
      have he : ‖e q x‖ = ρ q x * g (u q,x) := by
        simp only [e, g, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hρx]
      rw [he]
      by_cases hnear : dist x x₀ < δ
      · exact (mul_le_mul_of_nonneg_left (hUS hUq (hδS hnear)).le hρx).trans
          (by rw [mul_comm (ρ q x)]; exact le_add_of_nonneg_right hτ.le)
      · have hb := mul_le_mul (hfar x hx' (le_of_not_gt hnear)) (hG x hx').le (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ hC.ne'] at hb
        exact hb.trans (le_add_of_nonneg_left (mul_nonneg hτ.le hρx))
    have hi : ‖∫ x in a..b, e q x‖ ≤ ∫ x in a..b, τ * ρ q x + τ :=
      intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall hd)
        (((hq.1.const_mul τ).add_const τ).intervalIntegrable a b)
    rw [intervalIntegral.integral_add ((hq.1.const_mul τ).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hi
    refine hi.trans_lt ?_
    calc
      _ ≤ τ * (|mass| + 1) + (b - a) * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hMq.le hτ.le) le_rfl
      _ = τ * D := by rw [mul_comm (b - a), ← mul_add, add_right_comm]
      _ = ε / 2 := by
        dsimp only [τ]
        rw [← div_div, div_mul_cancel₀ _ hD.ne']
      _ < ε := half_lt_self hε
  have htarget := hε₀.add ((RCLike.continuous_ofReal.tendsto mass).comp hmass |>.mul_const F)
  simp only [Function.comp_def, zero_add] at htarget
  apply htarget.congr'
  filter_upwards [hρ] with q hq
  have h1 : Continuous fun x : ℝ => (ρ q x : 𝕜) := RCLike.continuous_ofReal.comp hq.1
  have h2 : Continuous fun x : ℝ => f (u q,x) := by fun_prop
  simp only [e, mul_sub]
  have hi1 : IntervalIntegrable (fun x => (ρ q x : 𝕜) * f (u q,x)) volume a b :=
    (h1.mul h2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => (ρ q x : 𝕜) * F) volume a b :=
    (h1.mul_const F).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
    RCLike.intervalIntegral_ofReal, sub_add_cancel]

end intervalIntegral
