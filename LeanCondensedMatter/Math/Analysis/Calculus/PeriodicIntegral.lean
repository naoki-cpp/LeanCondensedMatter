import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-! # Integrals and the fundamental theorem of calculus on rectangles -/

namespace MeasureTheory

open Set

/-- Closed-rectangle continuity suffices for integration over the half-open rectangle. -/
theorem _root_.ContinuousOn.integrableOn_Ico_prod_Ico
    {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ} {g : ℝ × ℝ → E}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn g (Ico a b ×ˢ Ico c d) :=
  (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

/-- The product integral over a half-open rectangle equals the iterated oriented interval integral
for ordered endpoints. Continuity on the closed rectangle suffices. -/
theorem setIntegral_prod_Ico_eq_intervalIntegral
    {a b c d : ℝ} {g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ x in a..b, ∫ y in c..d, g (x, y) := by
  rw [Measure.volume_eq_prod, setIntegral_prod g hg.integrableOn_Ico_prod_Ico]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Ico_eq_integral_Ioc]

/-- The integral of a second-coordinate derivative is the signed difference of the boundary
values, integrated along the first coordinate. Matching faces give cancellation. -/
theorem setIntegral_prod_Ico_eq_boundary_snd
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (x, t)) (g (x, y)) y) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ x in a..b, (f (x, d) - f (x, c)) := by
  rw [setIntegral_prod_Ico_eq_intervalIntegral hab hcd hg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hcd]
    exact hderiv x hx
  · exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd

/-- The first-coordinate version of the rectangle boundary formula. Coordinate exchange has
no orientation sign in the area integral. -/
theorem setIntegral_prod_Ico_eq_boundary_fst
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (t, y)) (g (x, y)) x) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ y in c..d, (f (b, y) - f (a, y)) := by
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico a b) (Ico c d) g,
    ← Measure.volume_eq_prod]
  exact setIntegral_prod_Ico_eq_boundary_snd (f := fun k => f k.swap) hcd hab
    (hg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩))
    (fun y hy x hx => hderiv x hx y hy)

/-- Coordinatewise FTC for a sum of partial derivatives on a rectangle.
The endpoint order in each face difference is upper minus lower. For a
curl use the negative of the first connection component in the second term. -/
theorem setIntegral_prod_Ico_deriv_add_eq_boundary
    {a b c d : ℝ} {A B f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => A (t, y)) (f (x, y)) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => B (x, t)) (g (x, y)) y) :
    (∫ p in Ico a b ×ˢ Ico c d, f p + g p) =
      (∫ y in c..d, A (b, y) - A (a, y)) + ∫ x in a..b, B (x, d) - B (x, c) := by
  rw [integral_add hf.integrableOn_Ico_prod_Ico hg.integrableOn_Ico_prod_Ico,
    setIntegral_prod_Ico_eq_boundary_fst hab hcd hf hx,
    setIntegral_prod_Ico_eq_boundary_snd hab hcd hg hy]

end MeasureTheory
