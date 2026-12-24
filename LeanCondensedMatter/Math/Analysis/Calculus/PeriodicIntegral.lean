import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-! # Integrals and the fundamental theorem of calculus on rectangles -/

namespace MeasureTheory

open Set

/-- The product integral over a half-open rectangle equals the iterated oriented interval integral
for ordered endpoints. Continuity on the closed rectangle suffices. -/
theorem setIntegral_prod_Ico_eq_intervalIntegral
    {a b c d : ℝ} {g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ x in a..b, ∫ y in c..d, g (x, y) := by
  have hi : IntegrableOn g (Ico a b ×ˢ Ico c d) :=
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod g hi]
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
    (hA : ContinuousOn A (Icc a b ×ˢ Icc c d)) (hB : ContinuousOn B (Icc a b ×ˢ Icc c d))
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => A (t, y)) (f (x, y)) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => B (x, t)) (g (x, y)) y) :
    (∫ p in Ico a b ×ˢ Ico c d, f p + g p) =
      ((∫ y in c..d, A (b, y)) - ∫ y in c..d, A (a, y)) +
      ((∫ x in a..b, B (x, d)) - ∫ x in a..b, B (x, c)) := by
  have hi {q : ℝ × ℝ → ℝ} (hq : ContinuousOn q (Icc a b ×ˢ Icc c d)) :
      IntegrableOn q (Ico a b ×ˢ Ico c d) :=
    (hq.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have hAi (x : ℝ) (h : x ∈ Icc a b) : IntervalIntegrable (fun y => A (x, y)) volume c d :=
    (hA.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy' => ⟨h, hy'⟩)).intervalIntegrable_of_Icc hcd
  have hBi (y : ℝ) (h : y ∈ Icc c d) : IntervalIntegrable (fun x => B (x, y)) volume a b :=
    (hB.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx' => ⟨hx', h⟩)).intervalIntegrable_of_Icc hab
  rw [integral_add (hi hf) (hi hg), setIntegral_prod_Ico_eq_boundary_fst hab hcd hf hx,
    setIntegral_prod_Ico_eq_boundary_snd hab hcd hg hy,
    intervalIntegral.integral_sub (hAi b ⟨hab, le_rfl⟩) (hAi a ⟨le_rfl, hab⟩),
    intervalIntegral.integral_sub (hBi d ⟨hcd, le_rfl⟩) (hBi c ⟨le_rfl, hcd⟩)]

end MeasureTheory
