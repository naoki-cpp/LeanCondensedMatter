import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Real interval-to-full-line integration

Pure analytic lemmas relating compactly supported functions to interval integration and
endpoint vanishing, together with a full-line encoding of an oriented interval integral using
indicator functions. No conservation law, transport convention, or physical dynamics is assumed.
-/

namespace MeasureTheory

noncomputable section

open Set
open scoped Interval

/-- A strict cutoff truncates an interval integral for a measure vanishing on singletons,
with no integrability assumption on the integrand. -/
theorem integral_indicator_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] {a b c : ℝ} (f : ℝ → E)
    (ha : a ≤ c) (hb : c ≤ b) :
    (∫ x in a..b, (Iio c).indicator f x ∂μ) = ∫ x in a..c, f x ∂μ := by
  calc
    (∫ x in a..b, (Iio c).indicator f x ∂μ) =
        ∫ x in a..b, (Iic c).indicator f x ∂μ := by
      apply intervalIntegral.integral_congr_ae
      have h : (Iio c).indicator f =ᵐ[μ] (Iic c).indicator f :=
        indicator_ae_eq_of_ae_eq_set Iio_ae_eq_Iic
      filter_upwards [h] with x hx
      exact fun _ => hx
    _ = ∫ x in a..c, f x ∂μ := intervalIntegral.integral_indicator ⟨ha, hb⟩

/-- A pairing that vanishes when its first argument is zero has the same interval
and full-line integrals if the first argument is supported inside the interval.
No continuity or integrability assertion is needed for this equality of total integrals. -/
theorem integral_pairing_eq_integral_of_tsupport_subset_Ioo
    {E F G : Type*} [Zero E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure ℝ} {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (B : E → F → G) (hzero : ∀ y, B 0 y = 0)
    (hf : tsupport f ⊆ Ioo a b) :
    (∫ x in a..b, B (f x) (g x) ∂μ) = ∫ x, B (f x) (g x) ∂μ := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have hfx : x ∈ Function.support f := by
    intro hz
    apply hx
    change B (f x) (g x) = 0
    rw [hz, hzero]
  have h := hf (subset_closure hfx)
  exact ⟨h.1, h.2.le⟩

/-- A function whose topological support is strictly inside an interval vanishes at both
endpoints. -/
theorem endpoint_values_eq_zero_of_tsupport_subset_Ioo
    {E : Type*} [Zero E] {a b : ℝ} {f : ℝ → E}
    (hf : tsupport f ⊆ Ioo a b) :
    f a = 0 ∧ f b = 0 := by
  constructor
  · by_contra ha
    have haTop : a ∈ tsupport f := subset_closure ha
    exact (lt_irrefl a (hf haTop).1)
  · by_contra hb
    have hbTop : b ∈ tsupport f := subset_closure hb
    exact (lt_irrefl b (hf hbTop).2)

/-- A full-line function encoding the oriented interval integral from `a` to `b`
as the difference of two restricted integrands. -/
noncomputable def orientedIntervalIntegrand {E : Type*} [AddGroup E]
    (f : ℝ → E) (a b energy : ℝ) : E :=
  (Ioc a b).indicator f energy - (Ioc b a).indicator f energy

theorem integrable_orientedIntervalIntegrand {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (f : ℝ → E) (a b : ℝ) (hf : IntervalIntegrable f μ a b) :
    Integrable (orientedIntervalIntegrand f a b) μ := by
  unfold orientedIntervalIntegrand
  exact (hf.1.integrable_indicator measurableSet_Ioc).sub
    (hf.2.integrable_indicator measurableSet_Ioc)

theorem integral_orientedIntervalIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} (f : ℝ → E) (a b : ℝ) (hf : IntervalIntegrable f μ a b) :
    (∫ energy : ℝ, orientedIntervalIntegrand f a b energy ∂μ) =
      ∫ energy in a..b, f energy ∂μ := by
  unfold orientedIntervalIntegrand
  rw [MeasureTheory.integral_sub
    (hf.1.integrable_indicator measurableSet_Ioc)
    (hf.2.integrable_indicator measurableSet_Ioc)]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.integral_indicator measurableSet_Ioc]
  rfl

end
end MeasureTheory
