import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Real interval-to-full-line integration

Strict cutoff and supported-pairing identities for interval integration, together with a full-line
encoding of an oriented interval integral using indicator functions. No conservation law, transport convention, or physical dynamics is assumed.
-/

namespace MeasureTheory

noncomputable section

open Set
open scoped Interval

/-- A strict cutoff truncates an integrable function on an interval for a measure
vanishing on singletons. -/
theorem integral_indicator_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [_complete : CompleteSpace E]
    {μ : Measure ℝ} [NullSingletonClass μ] {a b c : ℝ} (f : ℝ → E)
    (ha : a ≤ c) (hb : c ≤ b) (hf : IntervalIntegrable f μ a b) :
    (∫ x in a..b, (Iio c).indicator f x ∂μ) = ∫ x in a..c, f x ∂μ := by
  have _hcut : IntervalIntegrable ((Iio c).indicator f) μ a b := by
    rw [intervalIntegrable_iff]
    exact hf.def'.indicator measurableSet_Iio
  have _hclosed : IntervalIntegrable (({x | x ≤ c} : Set ℝ).indicator f) μ a b := by
    rw [intervalIntegrable_iff]
    exact hf.def'.indicator measurableSet_Iic
  have _hleft : IntervalIntegrable f μ a c := by
    refine hf.mono_set ?_
    rw [uIcc_of_le ha, uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc le_rfl hb
  refine Eq.trans ?_ (intervalIntegral.integral_indicator (f := f) ⟨ha, hb⟩)
  have h : (Iio c).indicator f =ᵐ[μ] (Iic c).indicator f :=
    indicator_ae_eq_of_ae_eq_set Iio_ae_eq_Iic
  exact intervalIntegral.integral_congr_ae (h.mono fun _ hx _ => hx)

/-- If the first argument is supported in the open interval and the pairing
vanishes at zero, interval integrability gives an integrable pairing on the line. -/
theorem integral_pairing_eq_integral_of_tsupport_subset_Ioo
    {E F G : Type*} [Zero E] [NormedAddCommGroup G] [NormedSpace ℝ G] [_complete : CompleteSpace G]
    {μ : Measure ℝ} {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (B : E → F → G) (hzero : ∀ y, B 0 y = 0)
    (hf : tsupport f ⊆ Ioo a b)
    (hpair : IntervalIntegrable (fun x => B (f x) (g x)) μ a b) :
    (∫ x in a..b, B (f x) (g x) ∂μ) = ∫ x, B (f x) (g x) ∂μ := by
  have hs : Function.support (fun x => B (f x) (g x)) ⊆ Ioc a b := by
    refine fun x hx => Ioo_subset_Ioc_self (hf (subset_closure ?_))
    exact fun hz => hx ((congrArg (fun z => B z (g x)) hz).trans (hzero _))
  have _hi := (integrableOn_iff_integrable_of_support_subset hs).mp hpair.1
  exact intervalIntegral.integral_eq_integral_of_support_subset hs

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
    [_complete : CompleteSpace E]
    {μ : Measure ℝ} (f : ℝ → E) (a b : ℝ) (hf : IntervalIntegrable f μ a b) :
    (∫ energy : ℝ, orientedIntervalIntegrand f a b energy ∂μ) =
      ∫ energy in a..b, f energy ∂μ := by
  have _hi := integrable_orientedIntervalIntegrand f a b hf
  have _hab : IntegrableOn f (Ioc a b) μ := hf.1
  have _hba : IntegrableOn f (Ioc b a) μ := hf.2
  unfold orientedIntervalIntegrand
  rw [MeasureTheory.integral_sub
    (hf.1.integrable_indicator measurableSet_Ioc)
    (hf.2.integrable_indicator measurableSet_Ioc)]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.integral_indicator measurableSet_Ioc]
  rfl

end
end MeasureTheory
