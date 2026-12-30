import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

set_option linter.style.header false

/-!
# Absolute continuity and the Bochner fundamental theorem of calculus

[Lee and O'Regan, p. 240, Theorem 1.1](https://dml.cz/bitstream/handle/10338.dmlcz/118577/CommentatMathUnivCarolRetro_34-1993-2_7.pdf#page=3)
assume the Banach-valued derivative exists almost everywhere and is Bochner integrable.
Absolute continuity alone need not give such a derivative in an arbitrary Banach space.
-/

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem absContinuous_integrable_primitive [_complete : CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f) {a b c : ℝ} (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := hf.intervalIntegrable
  have _hin (x y : ℝ) := (hi x y).norm
  have hnorm := (hi a b).norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i hi' => ?_) (h I hI hlen)⟩
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hi c _) (hi c _),
    intervalIntegral.integral_interval_sub_left (hi c _).norm (hi c _).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private theorem primitive_indicator_eq [_complete : CompleteSpace E] {f : ℝ → E} {a b c x : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Set.uIcc a b) (hx : x ∈ Set.uIcc a b) :
    (∫ t in c..x, (Set.uIoc a b).indicator f t) = ∫ t in c..x, f t := by
  have _hi := hf.mono_set (Set.uIcc_subset_uIcc hc hx)
  have _hg : Integrable ((Set.uIoc a b).indicator f) :=
    (integrable_indicator_iff measurableSet_uIoc).mpr hf.def'
  have _hi' : IntervalIntegrable ((Set.uIoc a b).indicator f) volume c x := _hg.intervalIntegrable
  apply intervalIntegral.integral_congr_ae_restrict
  exact (ae_restrict_mem measurableSet_uIoc).mono fun _ ht =>
    Set.indicator_of_mem (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hc hx) ht) _

/-- The indefinite Bochner integral of an interval-integrable function is absolutely
continuous. A pointwise bound on the integrand is not required. -/
theorem IntervalIntegrable.absolutelyContinuousOnInterval_primitive [_complete : CompleteSpace E] {f : ℝ → E}
    {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
  have _hi (x : ℝ) (hx : x ∈ Set.uIcc a b) := hf.mono_set (Set.uIcc_subset_uIcc hc hx)
  have hg : Integrable ((Set.uIoc a b).indicator f) :=
    (integrable_indicator_iff measurableSet_uIoc).mpr hf.def'
  have _hg (x : ℝ) : IntervalIntegrable ((Set.uIoc a b).indicator f) volume c x := hg.intervalIntegrable
  exact (absContinuous_integrable_primitive hg hc).congr fun _ hx => primitive_indicator_eq hf hc hx

/-- Local agreement with a primitive determines its derivative almost everywhere.
No values of the original integrand outside the given interval are needed. -/
theorem IntervalIntegrable.ae_hasDerivAt_of_eq_primitive [CompleteSpace E] {f F : ℝ → E}
    {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ Set.uIcc a b)
    (hF : ∀ x ∈ Set.uIcc a b, F x = ∫ t in c..x, f t) :
    ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt F (f x) x := by
  have _hi (x : ℝ) (hx : x ∈ Set.uIcc a b) := hf.mono_set (Set.uIcc_subset_uIcc hc hx)
  let g := (Set.uIoc a b).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_uIoc).mpr hf.def'
  have _hg (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have hmin : ∀ᵐ x : ℝ, x ≠ min a b := by simp [ae_iff]
  have hmax : ∀ᵐ x : ℝ, x ≠ max a b := by simp [ae_iff]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable, hmin, hmax] with x h h₁ h₂ hx
  have hleft : min a b < x := lt_of_le_of_ne hx.1 (Ne.symm h₁)
  have hright : x < max a b := lt_of_le_of_ne hx.2 h₂
  have he : g x = f x := Set.indicator_of_mem (show x ∈ Set.uIoc a b from ⟨hleft, hx.2⟩) _
  rw [← he]
  apply (h c).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hleft hright] with y hy
  exact (hF y hy).trans (primitive_indicator_eq hf hc hy).symm

/-- An absolutely continuous Banach-valued function recovers its increments from
a supplied almost-everywhere derivative. No uniform derivative bound is required. -/
theorem AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt [CompleteSpace E] {F F' : ℝ → E}
    {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) (hF' : IntervalIntegrable F' volume a b)
    (hderiv : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt F (F' x) x) :
    (∫ x in a..b, F' x) = F b - F a := by
  let g := (Set.uIoc a b).indicator F'
  have hg : Integrable g := (integrable_indicator_iff measurableSet_uIoc).mpr hF'.def'
  have _hi (x : ℝ) : IntervalIntegrable g volume a x := hg.intervalIntegrable
  let H (x : ℝ) := ∫ t in a..x, g t
  have hH : AbsolutelyContinuousOnInterval H a b := absContinuous_integrable_primitive hg (by simp)
  have hH' : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt H (F' x) x :=
    hF'.ae_hasDerivAt_of_eq_primitive (c := a) (by simp) fun _ hx =>
      primitive_indicator_eq hF' (by simp) hx
  have hzero : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt (F - H) 0 x := by
    filter_upwards [hderiv, hH'] with x hx hy hx'
    simpa only [sub_self] using (hx hx').sub (hy hx')
  obtain ⟨_, hconst⟩ := (hF.sub hH).const_of_ae_hasDerivAt_zero hzero
  have heq : F b - H b = F a - H a := (hconst b (by simp)).trans (hconst a (by simp)).symm
  rw [show H a = 0 by simp [H], sub_zero] at heq
  calc
    _ = H b := (primitive_indicator_eq hF' (by simp : a ∈ Set.uIcc a b) (by simp : b ∈ Set.uIcc a b)).symm
    _ = F b - (F b - H b) := (sub_sub_cancel _ _).symm
    _ = _ := by rw [heq]
