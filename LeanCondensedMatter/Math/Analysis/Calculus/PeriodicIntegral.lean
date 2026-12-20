import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-! # Boundary cancellation of partial derivatives on a rectangle -/

namespace MeasureTheory

open Set

/-- Integrating a partial derivative in the second coordinate over a half-open
rectangle gives zero when the corresponding primitive has matching endpoint
values on the two faces. No periodicity in the first coordinate is needed. -/
theorem setIntegral_prod_Ico_eq_zero_of_hasDerivAt_snd
    {a b c d : ℝ} (hcd : c ≤ d) (f g : ℝ × ℝ → ℝ)
    (hg : Continuous g)
    (hderiv : ∀ x y : ℝ, HasDerivAt (fun t => f (x, t)) (g (x, y)) y)
    (hboundary : ∀ x : ℝ, f (x, d) = f (x, c)) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = 0 := by
  have hgi : IntegrableOn g (Ico a b ×ˢ Ico c d) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod g hgi]
  have hinner (x : ℝ) : (∫ y in Ico c d, g (x, y)) = 0 := by
    have hcont : Continuous fun y => g (x, y) :=
      hg.comp (continuous_const.prodMk continuous_id)
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv x y)
        (hcont.intervalIntegrable c d), hboundary x, sub_self]
  simp only [hinner, integral_zero]

end MeasureTheory
