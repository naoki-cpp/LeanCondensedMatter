import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Absolute continuity and the Bochner fundamental theorem of calculus

[Lee and O'Regan, p. 240, Theorem 1.1](https://dml.cz/bitstream/handle/10338.dmlcz/118577/CommentatMathUnivCarolRetro_34-1993-2_7.pdf#page=3)
assume the Banach-valued derivative exists almost everywhere and is Bochner integrable.
Absolute continuity alone need not give such a derivative in an arbitrary Banach space.
-/

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The indefinite Bochner integral of an interval-integrable function is absolutely
continuous. A pointwise bound on the integrand is not required. -/
theorem IntervalIntegrable.absolutelyContinuousOnInterval_primitive [_complete : CompleteSpace E] {f : ℝ → E}
    {a b c : ℝ} (hf : IntervalIntegrable f volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, f t) a b := by
  have hnorm := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (h I hI hlen)⟩
  have integrable {x : ℝ} (hx : x ∈ Set.uIcc a b) : IntervalIntegrable f volume c x :=
    hf.mono_set' (by grind [Set.uIcc, Set.uIoc])
  obtain ⟨hx, hy⟩ := hI.left i hi
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left (integrable hx) (integrable hy),
    intervalIntegral.integral_interval_sub_left (integrable hx).norm (integrable hy).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- An absolutely continuous Banach-valued function recovers its increments from
a supplied almost-everywhere derivative. No uniform derivative bound is required. -/
theorem AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt [CompleteSpace E] {F F' : ℝ → E}
    {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) (hF' : IntervalIntegrable F' volume a b)
    (hderiv : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt F (F' x) x) :
    (∫ x in a..b, F' x) = F b - F a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g => ?_
  have hac := g.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have _hproj : IntervalIntegrable (fun x => g (F' x)) volume a b :=
    ⟨g.integrable_comp hF'.1, g.integrable_comp hF'.2⟩
  have _hderiv := hac.intervalIntegrable_deriv
  rw [← g.intervalIntegral_comp_comm hF', g.map_sub]
  refine Eq.trans (intervalIntegral.integral_congr_ae (g := deriv (g ∘ F)) ?_) hac.integral_deriv_eq_sub
  filter_upwards [hderiv] with x hx hmem
  exact (g.hasFDerivAt.comp_hasDerivAt x (hx (Set.uIoc_subset_uIcc hmem))).deriv.symm
