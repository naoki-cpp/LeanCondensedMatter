import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Integrals and the fundamental theorem of calculus on rectangles

Continuity on the closed rectangle suffices to express the integral over the product
of half-open intervals as an iterated interval integral. Integrating each partial
derivative gives the difference of the primitive on opposite faces. Periodicity is
unnecessary and can be used separately to cancel matching boundary values.
-/

namespace MeasureTheory

open Set

/-- Closed-rectangle continuity suffices for integration over the half-open rectangle. -/
theorem _root_.ContinuousOn.integrableOn_Ico_prod_Ico
    {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ} {g : ℝ × ℝ → E}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn g (Ico a b ×ˢ Ico c d) :=
  (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

private theorem intervalIntegrable_rectangle_slice
    {a b c d x : ℝ} {g : ℝ × ℝ → ℝ} (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun y => g (x, y)) volume c d :=
  (hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd

/-- Fubini gives integrability of the iterated integral on the first interval.
The pointwise inner integral exists on every slice of the closed rectangle. -/
private theorem intervalIntegrable_rectangle_outer
    {a b c d : ℝ} {g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => ∫ y in c..d, g (x, y)) volume a b := by
  have _hinner (x : ℝ) (hx : x ∈ Icc a b) := intervalIntegrable_rectangle_slice hcd hg hx
  have _hslice (x : ℝ) (hx : x ∈ Icc a b) := (_hinner x hx).1
  have hp : Integrable g ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono (Subset.refl _) Ioc_subset_Icc_self)
  have _ha := _hslice a (left_mem_Icc.mpr hab)
  have hout : IntervalIntegrable (fun x => ∫ y in Ioc c d, g (x, y)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hp.integral_prod_left
  apply hout.congr
  intro x hx
  rw [uIoc_of_le hab] at hx
  have _hx := _hinner x (Ioc_subset_Icc_self hx)
  have _hi := _hx.1
  exact (intervalIntegral.integral_of_le hcd).symm

/-- The product integral over a half-open rectangle equals the iterated oriented interval integral
for ordered endpoints. Continuity on the closed rectangle suffices. -/
theorem setIntegral_prod_Ico_eq_intervalIntegral
    {a b c d : ℝ} {g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ x in a..b, ∫ y in c..d, g (x, y) := by
  have _hinner (x : ℝ) (hx : x ∈ Icc a b) := intervalIntegrable_rectangle_slice hcd hg hx
  have _houter := intervalIntegrable_rectangle_outer hab hcd hg
  have heq : (volume : Measure (ℝ × ℝ)).restrict (Ico a b ×ˢ Ico c d) =
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ico_eq_restrict_Ioc,
      restrict_Ico_eq_restrict_Ioc]
  have hp : Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [← heq]
    exact hg.integrableOn_Ico_prod_Ico
  have _hslice (x : ℝ) (hx : x ∈ Ioc a b) := _hinner x (Ioc_subset_Icc_self hx)
  have _ht (x : ℝ) (hx : x ∈ Icc a b) := (_hinner x hx).1
  have _hit := hp.integral_prod_left
  have _hinterval : IntervalIntegrable (fun x => ∫ y in Ioc c d, g (x, y)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr _hit
  trans ∫ x in a..b, ∫ y in Ioc c d, g (x, y)
  · rw [heq, integral_prod g hp, intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have _hx := _hinner x hx
  have _hi := _hx.1
  exact (intervalIntegral.integral_of_le hcd).symm

private theorem integral_rectangle_slice_eq_boundary
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (x, t)) (g (x, y)) y)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in c..d, g (x, y)) = f (x, d) - f (x, c) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (intervalIntegrable_rectangle_slice hcd hg hx)
  rw [uIcc_of_le hcd]
  exact hderiv x hx

/-- No continuity of the primitive across slices is needed. Its face difference
equals the integrable inner integral on the interval by the fundamental theorem. -/
private theorem intervalIntegrable_boundary_snd
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (x, t)) (g (x, y)) y) :
    IntervalIntegrable (fun x => f (x, d) - f (x, c)) volume a b := by
  apply (intervalIntegrable_rectangle_outer hab hcd hg).congr
  intro x hx
  rw [uIoc_of_le hab] at hx
  exact integral_rectangle_slice_eq_boundary hcd hg hderiv (Ioc_subset_Icc_self hx)

/-- The integral of a second-coordinate derivative is the signed difference of the boundary
values, integrated along the first coordinate. Matching faces give cancellation. -/
theorem setIntegral_prod_Ico_eq_boundary_snd
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (x, t)) (g (x, y)) y) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ x in a..b, (f (x, d) - f (x, c)) := by
  have _hboundary := intervalIntegrable_boundary_snd hab hcd hg hderiv
  have _hinner (x : ℝ) (hx : x ∈ Icc a b) := intervalIntegrable_rectangle_slice hcd hg hx
  have _houter := intervalIntegrable_rectangle_outer hab hcd hg
  have _hslice (x : ℝ) (hx : x ∈ uIcc a b) :=
    _hinner x (by simpa [uIcc_of_le hab] using hx)
  rw [setIntegral_prod_Ico_eq_intervalIntegral hab hcd hg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun _ hx => integral_rectangle_slice_eq_boundary hcd hg hderiv hx

private theorem intervalIntegrable_boundary_fst
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (t, y)) (g (x, y)) x) :
    IntervalIntegrable (fun y => f (b, y) - f (a, y)) volume c d :=
  intervalIntegrable_boundary_snd (f := fun k => f k.swap) hcd hab
    (hg.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩))
    (fun y hy x hx => hderiv x hx y hy)

/-- The first-coordinate version of the rectangle boundary formula. Coordinate exchange has
no orientation sign in the area integral. -/
theorem setIntegral_prod_Ico_eq_boundary_fst
    {a b c d : ℝ} {f g : ℝ × ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f (t, y)) (g (x, y)) x) :
    (∫ p in Ico a b ×ˢ Ico c d, g p) = ∫ y in c..d, (f (b, y) - f (a, y)) := by
  have _hboundary := intervalIntegrable_boundary_fst hab hcd hg hderiv
  have _hp : IntegrableOn g (Ico a b ×ˢ Ico c d) (volume.prod volume) := hg.integrableOn_Ico_prod_Ico
  have _hswap := (hg.comp continuous_swap.continuousOn
    (s := Icc c d ×ˢ Icc a b) (fun _ h => ⟨h.2, h.1⟩)).integrableOn_Ico_prod_Ico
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
  have _hA := intervalIntegrable_boundary_fst hab hcd hf hx
  have _hB := intervalIntegrable_boundary_snd hab hcd hg hy
  have _hsum := (hf.add hg).integrableOn_Ico_prod_Ico
  rw [integral_add hf.integrableOn_Ico_prod_Ico hg.integrableOn_Ico_prod_Ico,
    setIntegral_prod_Ico_eq_boundary_fst hab hcd hf hx,
    setIntegral_prod_Ico_eq_boundary_snd hab hcd hg hy]

end MeasureTheory
