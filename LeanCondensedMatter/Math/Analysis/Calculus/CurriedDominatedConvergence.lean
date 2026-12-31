import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

set_option linter.style.header false

/-!
# Dominated convergence in an ordered pair of limits

The curried filter need not have a countable basis even when both factors do.
Extract two sequences from any failure of convergence, and apply the
upper Fatou inequality first along each inner sequence and then along the
outer sequence.
-/

namespace MeasureTheory

open Filter
open scoped ENNReal Topology

/-- A measurable nonnegative family with an eventual integrable majorant
converges in integral to zero along a curried pair of countably based filters,
provided it converges pointwise almost everywhere along that same filter. -/
theorem tendsto_lintegral_curry_zero_of_dominated_convergence
    {ι κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (l : Filter ι) (k : Filter κ) [l.IsCountablyGenerated] [k.IsCountablyGenerated]
    (F : ι × κ → X → ℝ≥0∞) (bound : X → ℝ≥0∞)
    (hb : ∫⁻ x, bound x ∂μ ≠ ⊤)
    (hF : ∀ᶠ q in l.curry k, Measurable (F q) ∧ F q ≤ᵐ[μ] bound)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q => F q x) (l.curry k) (𝓝 0)) :
    Tendsto (fun q => ∫⁻ x, F q x ∂μ) (l.curry k) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra! hbad
  have hfq : ∃ᶠ q in l.curry k,
      ε ≤ (∫⁻ x, F q x ∂μ) ∧ (Measurable (F q) ∧ F q ≤ᵐ[μ] bound) := by
    exact (not_eventually.mp hbad).and_eventually hF |>.mono (fun _ h => ⟨le_of_lt (not_not.mp h.1), h.2⟩)
  rw [frequently_curry_iff] at hfq
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently hfq
  choose v hv hv' using fun n => exists_seq_forall_of_frequently (hu' n)
  let A (n j : ℕ) := F (u n, v n j)
  let B (n : ℕ) (x : X) := limsup (fun j => A n j x) atTop
  have hm (n j : ℕ) : Measurable (A n j) := (hv' n j).2.1
  have hA (n j : ℕ) : A n j ≤ᵐ[μ] bound := (hv' n j).2.2
  have hB (n : ℕ) : B n ≤ᵐ[μ] bound := by
    filter_upwards [ae_all_iff.mpr (hA n)] with x hx
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hx)
  have hlarge (n : ℕ) : ε ≤ ∫⁻ x, B n x ∂μ := by
    apply le_trans _ (limsup_lintegral_le bound (hm n) (hA n) hb)
    exact le_limsup_of_le (by isBoundedDefault) fun b hb' => by
      obtain ⟨j, hj⟩ := hb'.exists
      exact (hv' n j).1.trans hj
  have hzero : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    rw [ENNReal.tendsto_nhds_zero]
    intro t ht
    have h := ENNReal.tendsto_nhds_zero.mp hx t ht
    rw [eventually_curry_iff] at h
    filter_upwards [hu.eventually h] with n hn
    exact limsup_le_of_le (by isBoundedDefault) ((hv n).eventually hn)
  have hT := tendsto_lintegral_of_dominated_convergence bound
    (fun n => Measurable.limsup (hm n)) hB hb hzero
  simp only [lintegral_zero] at hT
  have he : ∀ᶠ n : ℕ in atTop, ∫⁻ x, B n x ∂μ < ε :=
    hT.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := he.exists
  exact hn.not_ge (hlarge n)

/-- A bounded measurable family on a finite measure space obeys dominated convergence
under an ordered pair of limits. This does not turn the two limits into a joint limit. -/
theorem tendsto_integral_curry_of_norm_le_const
    {ι κ X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [_complete : CompleteSpace E]
    (l : Filter ι) (k : Filter κ) [l.IsCountablyGenerated] [k.IsCountablyGenerated]
    [NeBot l] [NeBot k]
    (F : ι × κ → X → E) (f : X → E) (hf : Measurable f)
    (C : ℝ) (hF : ∀ᶠ q in l.curry k, Measurable (F q) ∧ ∀ᵐ x ∂μ, ‖F q x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q => F q x) (l.curry k) (𝓝 (f x))) :
    Integrable f μ ∧ (∀ᶠ q in l.curry k, Integrable (F q) μ) ∧
    Tendsto (fun q => ∫ x, F q x ∂μ) (l.curry k) (𝓝 (∫ x, f x ∂μ)) := by
  classical
  letI : NeBot (l.curry k) := by
    constructor
    intro h
    obtain ⟨_, hx⟩ := (eventually_curry_iff.mp
      (show ∀ᶠ _ in l.curry k, False by simp [h])).exists
    exact hx.exists.choose_spec
  have hI (q : ι × κ) (hm : Measurable (F q)) (hb : ∀ᵐ x ∂μ, ‖F q x‖ ≤ C) :
      Integrable (F q) μ := (integrable_const C).mono' hm.aestronglyMeasurable hb
  -- Sequential samples give one common full-measure set for the bound.
  have hfreq : ∃ᶠ q in l.curry k, Measurable (F q) ∧ ∀ᵐ x ∂μ, ‖F q x‖ ≤ C := hF.frequently
  rw [frequently_curry_iff] at hfreq
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently hfreq
  choose v hv hv' using fun n => exists_seq_forall_of_frequently (hu' n)
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => (hv' n j).2))] with x hx hdom
    by_contra! hbad
    have h := hx.norm.eventually (Ioi_mem_nhds hbad)
    rw [eventually_curry_iff] at h
    obtain ⟨n, hn⟩ := (hu.eventually h).exists
    obtain ⟨j, hj⟩ := ((hv n).eventually hn).exists
    exact hj.not_ge (hdom n j)
  have hfI : Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable hfb
  have hFI : ∀ᶠ q in l.curry k, Integrable (F q) μ :=
    hF.mono fun q hq => hI q hq.1 hq.2
  refine ⟨hfI, hFI, ?_⟩
  let A q x := ENNReal.ofReal ‖F q x - f x‖
  have hAt : Tendsto (fun q => ∫⁻ x, A q x ∂μ) (l.curry k) (𝓝 0) := by
    apply tendsto_lintegral_curry_zero_of_dominated_convergence l k _ (fun _ => ENNReal.ofReal (C + C))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [hF] with q hq
      refine ⟨(hq.1.sub hf).norm.ennreal_ofReal, ?_⟩
      filter_upwards [hq.2, hfb] with x hx h'x
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add hx h'x))
    · filter_upwards [hlim] with x hx
      simpa only [A, Function.comp_def, sub_self, norm_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.sub_const (f x)).norm)
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  change ∀ᶠ q in l.curry k, (∫ x, F q x ∂μ) ∈ s
  filter_upwards [hFI, hAt.eventually (Iio_mem_nhds (show 0 < ENNReal.ofReal ε by positivity))] with q hqI he
  have _hdiff := hqI.sub hfI
  apply hsub
  rw [Metric.mem_ball, dist_eq_norm, ← integral_sub hqI hfI]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.mp
    ((by simpa only [A, ← ofReal_norm] using
      eNorm_integral_le_lintegral_eNorm (μ := μ) (fun x => F q x - f x) :
        ENNReal.ofReal ‖∫ x, F q x - f x ∂μ‖ ≤ ∫⁻ x, A q x ∂μ).trans_lt he)

end MeasureTheory

/-- Compose an outer limit with inner limits that hold eventually. The curried
filter permits the inner neighborhood to depend on the outer parameter. -/
theorem Filter.Tendsto.curry_nhds {α β X : Type*} [TopologicalSpace X]
    {l : Filter α} {k : Filter β} {f : α × β → X} {g : α → X} {x : X}
    (hg : Filter.Tendsto g l (nhds x))
    (hf : ∀ᶠ a in l, Filter.Tendsto (fun b => f (a, b)) k (nhds (g a))) :
    Filter.Tendsto f (l.curry k) (nhds x) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨t, hts, ht, hx⟩ := mem_nhds_iff.mp hs
  rw [Filter.mem_curry_iff]
  filter_upwards [hg.eventually (ht.mem_nhds hx), hf] with a ha h
  exact h.eventually (Filter.mem_of_superset (ht.mem_nhds ha) hts)
