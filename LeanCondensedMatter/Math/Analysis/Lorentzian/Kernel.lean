import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Scalar Lorentzian kernels and integrals

This module owns the model-independent scalar Lorentzian kernel that appears in retarded-minus-
advanced resolvent differences,

```text
L_η(x) = η / (η² + x²).
```

It proves the elementary scalar resolvent identity, continuity and finite-interval integrability at
nonzero broadening, exact finite-interval integrals, symmetric-window mass bounds and convergence
to `π`, and vanishing mass between fixed nested positive windows as `η → 0⁺`.

No Hamiltonian, band structure, current operator, occupation function, conductivity normalization,
or concrete transport model appears here.
-/

namespace Lorentzian

noncomputable section

open Filter

/-- Real Lorentzian kernel carrying the scalar retarded-minus-advanced spectral weight.
At zero width the pointwise kernel is set to zero. The delta mass is obtained only by a limit. -/
def spectralKernel (offset broadening : ℝ) : ℝ :=
  if broadening = 0 then 0 else broadening / (broadening ^ 2 + offset ^ 2)

/-- The sum of the two oppositely detuned Laplace denominators is twice the
real Lorentzian at a nonzero rate. -/
theorem inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel
    (offset rate : ℝ) (hr : rate ≠ 0) :
    ((rate : ℂ) + Complex.I * (offset : ℂ))⁻¹ +
      ((rate : ℂ) - Complex.I * (offset : ℂ))⁻¹ =
      ((2 * spectralKernel offset rate : ℝ) : ℂ) := by
  have _hp : Complex.normSq ((rate : ℂ) + Complex.I * (offset : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr (fun h => hr (by simpa using congrArg Complex.re h))).ne'
  have _hm : Complex.normSq ((rate : ℂ) - Complex.I * (offset : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr (fun h => hr (by simpa using congrArg Complex.re h))).ne'
  have _hd : rate * rate + offset * offset ≠ 0 := by
    rw [← sq, ← sq]
    positivity
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Complex.inv_re, Complex.normSq_apply, spectralKernel, hr, sq, two_mul, div_eq_mul_inv]
  · rw [Complex.ofReal_im]
    simp [Complex.inv_im, Complex.normSq_apply, neg_div]

/-- At nonzero width, two branches carry identical spectral weights only
at coincident energies or at their midpoint. -/
theorem spectralKernel_sub_eq_iff
    (ε a b Γ : ℝ) (hΓ : Γ ≠ 0) :
    spectralKernel (ε - a) Γ = spectralKernel (ε - b) Γ ↔ a = b ∨ 2 * ε = a + b := by
  have hda : Γ ^ 2 + (ε - a) ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hΓ, sq_nonneg (ε - a)]
  have hdb : Γ ^ 2 + (ε - b) ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hΓ, sq_nonneg (ε - b)]
  simp only [spectralKernel, ite_eq_right hΓ]
  rw [div_eq_div_iff hda hdb, mul_right_inj' hΓ]
  rw [← sub_eq_zero, show Γ ^ 2 + (ε - b) ^ 2 - (Γ ^ 2 + (ε - a) ^ 2) =
    (a - b) * (2 * ε - (a + b)) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For nonnegative broadening the Lorentzian spectral kernel is nonnegative. -/
theorem spectralKernel_nonneg
    (offset broadening : ℝ) (hbroadening : 0 ≤ broadening) :
    0 ≤ spectralKernel offset broadening := by
  unfold spectralKernel
  split <;> positivity

/-- Multiplication by the nonnegative Lorentzian kernel preserves a complex norm majorant. -/
theorem norm_spectralKernel_mul_le
    (offset broadening C : ℝ) (z : ℂ) (hbroadening : 0 ≤ broadening)
    (hz : ‖z‖ ≤ C) :
    ‖(spectralKernel offset broadening : ℂ) * z‖ ≤ C * spectralKernel offset broadening := by
  have hkernel := spectralKernel_nonneg offset broadening hbroadening
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkernel,
    mul_comm (spectralKernel offset broadening) ‖z‖]
  exact mul_le_mul_of_nonneg_right hz hkernel

/-- For nonzero broadening the Lorentzian kernel is continuous as a function of energy offset. -/
theorem continuous_spectralKernel_fixed_broadening
    (broadening : ℝ) (hbroadening : broadening ≠ 0) :
    Continuous (fun offset : ℝ => spectralKernel offset broadening) := by
  have hden : ∀ offset : ℝ, broadening ^ 2 + offset ^ 2 ≠ 0 := by
    intro offset
    nlinarith [sq_pos_of_ne_zero hbroadening]
  simp only [spectralKernel, ite_eq_right hbroadening]
  exact continuous_const.div
    ((continuous_const.pow 2).add (continuous_id.pow 2)) hden

/-- The kernel is interval integrable, including its pointwise zero-width extension. -/
theorem intervalIntegrable_spectralKernel (lower upper broadening : ℝ) :
    IntervalIntegrable (fun offset : ℝ => spectralKernel offset broadening)
      MeasureTheory.volume lower upper := by
  by_cases hbroadening : broadening = 0
  · simp [spectralKernel, hbroadening]
  exact (continuous_spectralKernel_fixed_broadening broadening hbroadening).intervalIntegrable
    (μ := MeasureTheory.volume) lower upper

/-- A pointwise Lorentzian majorant bounds the integral norm by the exact interval kernel mass. -/
theorem norm_integral_le_mul_integral_spectralKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [_complete : CompleteSpace E]
    (f : ℝ → E) (lower upper broadening C : ℝ)
    (hab : lower ≤ upper) (_hi : IntervalIntegrable f MeasureTheory.volume lower upper)
    (hbound : ∀ offset ∈ Set.Ioc lower upper, ‖f offset‖ ≤ C * spectralKernel offset broadening) :
    ‖∫ offset in lower..upper, f offset‖ ≤
      C * (∫ offset in lower..upper, spectralKernel offset broadening) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · filter_upwards with offset
    exact hbound offset
  · exact (intervalIntegrable_spectralKernel lower upper broadening).const_mul C

private theorem intervalIntegrable_offShell
    (weight : ℝ → ℂ) (offset : ℝ → ℝ) (a b width : ℝ)
    (hi : IntervalIntegrable weight MeasureTheory.volume a b)
    (hc : ContinuousOn offset (Set.uIcc a b))
    (hsep : ∀ p ∈ Set.uIcc a b, offset p ≠ 0) :
    IntervalIntegrable (fun p => weight p * (((offset p ^ 2 + width ^ 2 : ℝ) : ℂ))⁻¹)
      MeasureTheory.volume a b := by
  have hne (p : ℝ) (hp : p ∈ Set.uIcc a b) :
      ((offset p ^ 2 + width ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hsep p hp)) (sq_nonneg width)).ne'
  have hg : ContinuousOn (fun p => (((offset p ^ 2 + width ^ 2 : ℝ) : ℂ))⁻¹) (Set.uIcc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((hc.pow 2).add continuousOn_const)).inv₀ hne
  exact hi.mul_continuousOn hg

/-- A bounded complex weight separated from the pole has a width-linear integral bound.
An integrable weight and a continuous offset suffice even when the width vanishes. -/
theorem norm_width_mul_integral_offShell_le
    (weight : ℝ → ℂ) (offset : ℝ → ℝ) (a b width δ C : ℝ)
    (hab : a ≤ b) (hδ : 0 < δ)
    (hi : IntervalIntegrable weight MeasureTheory.volume a b)
    (hc : ContinuousOn offset (Set.Icc a b))
    (hweight : ∀ p ∈ Set.Icc a b, ‖weight p‖ ≤ C)
    (hsep : ∀ p ∈ Set.Icc a b, δ ≤ |offset p|) :
    ‖(width : ℂ) * ∫ p in a..b,
      weight p * (((offset p ^ 2 + width ^ 2 : ℝ) : ℂ))⁻¹‖ ≤
      (b - a) * (|width| * C / δ ^ 2) := by
  have _hi := intervalIntegrable_offShell weight offset a b width hi
    (by rwa [Set.uIcc_of_le hab]) (by
      rw [Set.uIcc_of_le hab]
      exact fun p hp => abs_pos.mp (hδ.trans_le (hsep p hp)))
  have _hscaled := _hi.const_mul (width : ℂ)
  rw [← intervalIntegral.integral_const_mul]
  have hpoint (p : ℝ) (hp : p ∈ Set.Icc a b) :
      ‖(width : ℂ) * (weight p * (((offset p ^ 2 + width ^ 2 : ℝ) : ℂ))⁻¹)‖ ≤
        |width| * C / δ ^ 2 := by
    have hsquared : δ ^ 2 ≤ offset p ^ 2 :=
      (pow_le_pow_left₀ hδ.le (hsep p hp) 2).trans_eq (sq_abs _)
    have hd : δ ^ 2 ≤ offset p ^ 2 + width ^ 2 :=
      hsquared.trans (le_add_of_nonneg_right (sq_nonneg width))
    have hdPos : 0 < offset p ^ 2 + width ^ 2 :=
      (sq_pos_of_pos hδ).trans_le hd
    have hinv := (inv_le_inv₀ hdPos (sq_pos_of_pos hδ)).2 hd
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, abs_of_pos hdPos]
    calc
      _ ≤ |width| * (C * (δ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hweight p hp) hinv (inv_nonneg.mpr hdPos.le)
            ((norm_nonneg (weight p)).trans (hweight p hp))) (abs_nonneg width)
      _ = _ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := |width| * C / δ ^ 2)
    (f := fun p => (width : ℂ) *
      (weight p * (((offset p ^ 2 + width ^ 2 : ℝ) : ℂ))⁻¹))
    (by
      intro p hp
      exact hpoint p (by simpa [Set.uIcc_of_le hab] using Set.uIoc_subset_uIcc hp))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm (|width| * C / δ ^ 2)] using hnorm

/-- A separated offset gives an integrable weighted inverse denominator
eventually, even if the limiting width is zero. -/
theorem eventually_intervalIntegrable_offShell
    {ι : Type*} {l : Filter ι}
    (weight : ι → ℝ → ℂ) (offset : ι → ℝ → ℝ) (width : ι → ℝ)
    (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (hi : ∀ᶠ t in l, IntervalIntegrable (weight t) MeasureTheory.volume a b)
    (hc : ∀ᶠ t in l, ContinuousOn (offset t) (Set.Icc a b))
    (hsep : ∀ᶠ t in l, ∀ p ∈ Set.Icc a b, δ ≤ |offset t p|) :
    ∀ᶠ t in l, IntervalIntegrable (fun p =>
      weight t p * (((offset t p ^ 2 + width t ^ 2 : ℝ) : ℂ))⁻¹) MeasureTheory.volume a b := by
  filter_upwards [hi, hc, hsep] with t ht ho hs
  apply intervalIntegrable_offShell _ _ _ _ _ ht
  · rwa [Set.uIcc_of_le hab]
  · rw [Set.uIcc_of_le hab]
    exact fun p hp => abs_pos.mp (hδ.trans_le (hs p hp))

/-- A uniformly bounded off-shell weight has vanishing width-scaled integral as the
width tends to zero, even when the offset and weight depend on the limiting parameter. -/
theorem tendsto_width_mul_integral_offShell_zero
    {ι : Type*} {l : Filter ι}
    (weight : ι → ℝ → ℂ) (offset : ι → ℝ → ℝ) (width : ι → ℝ)
    (a b δ C : ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (hwidth : Tendsto width l (nhds 0))
    (hi : ∀ᶠ t in l, IntervalIntegrable (weight t) MeasureTheory.volume a b)
    (hc : ∀ᶠ t in l, ContinuousOn (offset t) (Set.Icc a b))
    (hweight : ∀ᶠ t in l, ∀ p ∈ Set.Icc a b, ‖weight t p‖ ≤ C)
    (hsep : ∀ᶠ t in l, ∀ p ∈ Set.Icc a b, δ ≤ |offset t p|) :
    have _hi := eventually_intervalIntegrable_offShell weight offset width a b δ hab hδ hi hc hsep
    Tendsto (fun t => (width t : ℂ) * ∫ p in a..b,
      weight t p * (((offset t p ^ 2 + width t ^ 2 : ℝ) : ℂ))⁻¹) l (nhds 0) := by
  intro hwint
  have hupper : Tendsto (fun t => (b - a) * (|width t| * C / δ ^ 2)) l (nhds 0) := by
    simpa using (((hwidth.abs.mul_const C).div_const (δ ^ 2)).const_mul (b - a))
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hsep, hwint] with t hs _hint
    exact norm_nonneg _
  filter_upwards [hi, hc, hweight, hsep, hwint] with t ht ho hw hs _hint
  exact norm_width_mul_integral_offShell_le (weight t) (offset t) a b (width t) δ C
    hab hδ ht ho hw hs

/-- For nonzero width, `Gᴿ − Gᴬ = -2i L_η` with the `(z − E)⁻¹` convention. -/
theorem inv_add_I_sub_inv_sub_I_eq_spectralKernel
    (offset broadening : ℝ) (hb : broadening ≠ 0) :
    ((offset : ℂ) + (broadening : ℂ) * Complex.I)⁻¹ -
        ((offset : ℂ) - (broadening : ℂ) * Complex.I)⁻¹ =
      (-2 * Complex.I) * (spectralKernel offset broadening : ℂ) := by
  have hR : (offset : ℂ) + broadening * Complex.I =
      ((broadening : ℂ) - Complex.I * offset) * Complex.I := by
    rw [sub_mul, mul_right_comm Complex.I, Complex.I_mul_I]; ring
  have hA : (offset : ℂ) - broadening * Complex.I =
      -(((broadening : ℂ) + Complex.I * offset) * Complex.I) := by
    rw [add_mul, mul_right_comm Complex.I, Complex.I_mul_I]; ring
  rw [hR, hA, inv_neg, sub_neg_eq_add, mul_inv, mul_inv, Complex.inv_I,
    ← add_mul, add_comm, inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel _ _ hb]
  push_cast
  ring

/-- Exact finite-interval mass of the Lorentzian kernel at nonzero broadening. -/
theorem integral_spectralKernel
    (lower upper broadening : ℝ) (hbroadening : broadening ≠ 0) :
    (∫ offset in lower..upper, spectralKernel offset broadening) =
      Real.arctan (upper / broadening) - Real.arctan (lower / broadening) := by
  have hi : IntervalIntegrable (fun x => broadening / (broadening ^ 2 + x ^ 2))
      MeasureTheory.volume lower upper := by
    simpa only [spectralKernel, ite_eq_right hbroadening] using
      intervalIntegrable_spectralKernel lower upper broadening
  have _hi' : IntervalIntegrable (fun x => broadening / (x ^ 2 + broadening ^ 2))
      MeasureTheory.volume lower upper := by simpa only [add_comm] using hi
  simpa [spectralKernel, hbroadening, add_comm] using
    (integral_div_sq_add_sq (a := lower) (b := upper) (c := broadening))

/-- On a symmetric interval the Lorentzian mass is `2 arctan(radius / η)`. -/
theorem integral_spectralKernel_symmetric
    (radius broadening : ℝ) (hbroadening : broadening ≠ 0) :
    (∫ offset in -radius..radius, spectralKernel offset broadening) =
      2 * Real.arctan (radius / broadening) := by
  rw [integral_spectralKernel _ _ _ hbroadening, neg_div, Real.arctan_neg,
    sub_neg_eq_add, two_mul]

/-- For every fixed positive distance, `arctan(distance / η)` tends to `π / 2` as positive
broadening tends to zero. -/
theorem tendsto_arctan_pos_div_broadening
    (distance : ℝ) (hdistance : 0 < distance) :
    Tendsto
      (fun broadening : ℝ => Real.arctan (distance / broadening))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi / 2)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin
    (Real.tendsto_arctan_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hdistance))
  refine h.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
  intro broadening _hbroadening
  change 0 < broadening at _hbroadening
  exact congrArg Real.arctan (div_eq_mul_inv distance broadening).symm

/-- Negative distances give the negative half-mass arctangent limit. -/
theorem tendsto_arctan_neg_div_broadening
    (distance : ℝ) (hdistance : distance < 0) :
    Tendsto
      (fun broadening : ℝ => Real.arctan (distance / broadening))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.pi / 2)) := by
  have h := (tendsto_arctan_pos_div_broadening (-distance) (neg_pos.mpr hdistance)).neg
  rw [← neg_div] at h
  refine h.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
  intro broadening _hbroadening
  change 0 < broadening at _hbroadening
  simp only [neg_div, Real.arctan_neg, neg_neg]

/-- At nonzero broadening the symmetric Lorentzian mass is strictly smaller than `π`. -/
theorem integral_spectralKernel_symmetric_lt_pi
    (radius broadening : ℝ) (hbroadening : broadening ≠ 0) :
    (∫ offset in -radius..radius,
      spectralKernel offset broadening) < Real.pi := by
  rw [integral_spectralKernel_symmetric _ _ hbroadening]
  linarith [Real.arctan_lt_pi_div_two (radius / broadening)]

/-- A constant complex prefactor scales the uniform symmetric-window norm bound by its norm. -/
theorem norm_const_mul_integral_le_mul_pi_of_spectralKernel_bound
    (f : ℝ → ℂ) (c : ℂ) (radius broadening C : ℝ)
    (hradius : 0 ≤ radius) (hbroadening : broadening ≠ 0) (hC : 0 ≤ C)
    (hi : IntervalIntegrable f MeasureTheory.volume (-radius) radius)
    (hbound : ∀ offset ∈ Set.Ioc (-radius) radius,
      ‖f offset‖ ≤ C * spectralKernel offset broadening) :
    ‖c * (∫ offset in -radius..radius, f offset)‖ ≤ ‖c‖ * (C * Real.pi) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_integral_le_mul_integral_spectralKernel f (-radius) radius broadening C
      (by linarith) hi hbound).trans
      (mul_le_mul_of_nonneg_left
        (integral_spectralKernel_symmetric_lt_pi radius broadening hbroadening).le hC))
    (norm_nonneg c)

/-- Every fixed positive symmetric neighborhood captures asymptotic Lorentzian mass `π` as the
broadening tends to zero from the positive side. -/
theorem tendsto_integral_spectralKernel_symmetric
    (radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ offset in -radius..radius, spectralKernel offset broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds Real.pi) := by
  have hmass := (tendsto_arctan_pos_div_broadening radius hradius).const_mul 2
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at hmass
  refine hmass.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
  intro broadening hbroadening
  change 0 < broadening at hbroadening
  exact (integral_spectralKernel_symmetric radius broadening hbroadening.ne').symm

/-- Signed difference between the outer and inner symmetric-window Lorentzian masses.
For nonnegative broadening and nested nonnegative radii this is the mass in the two
outer segments; without these conditions it need not be nonnegative. -/
def spectralTailMass (innerRadius outerRadius broadening : ℝ) : ℝ :=
  (∫ offset in -outerRadius..outerRadius,
      spectralKernel offset broadening) -
    (∫ offset in -innerRadius..innerRadius,
      spectralKernel offset broadening)

/-- Exact arctangent form of the symmetric Lorentzian tail mass. -/
theorem spectralTailMass_eq_two_mul_arctan_sub
    (innerRadius outerRadius broadening : ℝ) (hbroadening : broadening ≠ 0) :
    spectralTailMass innerRadius outerRadius broadening =
      2 * (Real.arctan (outerRadius / broadening) -
        Real.arctan (innerRadius / broadening)) := by
  rw [spectralTailMass,
    integral_spectralKernel_symmetric outerRadius broadening hbroadening,
    integral_spectralKernel_symmetric innerRadius broadening hbroadening, mul_sub]

/-- For any two fixed positive radii, the difference of their Lorentzian
symmetric-window masses tends to zero as broadening approaches zero
from the positive side. No nesting condition on the radii is needed. -/
theorem tendsto_spectralTailMass_zero
    (innerRadius outerRadius : ℝ)
    (hinner : 0 < innerRadius) (houter : 0 < outerRadius) :
    Tendsto
      (fun broadening : ℝ =>
        spectralTailMass innerRadius outerRadius broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hOuterMass :=
    tendsto_integral_spectralKernel_symmetric outerRadius houter
  have hInnerMass :=
    tendsto_integral_spectralKernel_symmetric innerRadius hinner
  have htail := hOuterMass.sub hInnerMass
  simpa [spectralTailMass] using htail

end

end Lorentzian

/-!
# Weighted Lorentzian windows

This module owns representation-independent facts for multiplying the scalar Lorentzian kernel by a
weight that agrees almost everywhere with a constant on a centered finite window. Such a weight
factors out exactly, and therefore inherits the `π` symmetric-window mass in the positive
zero-broadening limit.

No occupation convention, Hamiltonian, band structure, current operator, or transport observable
appears here.
-/

namespace Lorentzian

noncomputable section

open Filter MeasureTheory

private theorem intervalIntegrable_shifted_kernel (a b center broadening : ℝ) :
    IntervalIntegrable (fun x => spectralKernel (x - center) broadening) volume a b := by
  by_cases h : broadening = 0
  · simp [spectralKernel, h]
  exact ((continuous_spectralKernel_fixed_broadening _ h).comp
    (continuous_id.sub continuous_const)).intervalIntegrable _ _

private theorem intervalIntegrable_weight_spectralKernel
    (weight : ℝ → ℝ) (center value radius broadening : ℝ)
    (hweight : ∀ᵐ energy ∂(volume : Measure ℝ),
      energy ∈ Set.uIcc (center - radius) (center + radius) → weight energy = value) :
    IntervalIntegrable (fun energy => weight energy * spectralKernel (energy - center) broadening)
      volume (center - radius) (center + radius) := by
  apply ((intervalIntegrable_shifted_kernel (center - radius) (center + radius)
    center broadening).const_mul value).congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hweight] with x hx hmem
  rw [hx (Set.uIoc_subset_uIcc hmem)]

/-- If a weight is almost everywhere constant on the centered integration window, it factors out
exactly and the remaining energy integral is the centered Lorentzian mass. -/
theorem integral_weight_mul_spectralKernel_of_ae_eq_const_on
    (weight : ℝ → ℝ) (center value radius broadening : ℝ)
    (hweight : ∀ᵐ energy ∂(volume : Measure ℝ),
      energy ∈ Set.uIcc (center - radius) (center + radius) → weight energy = value) :
    (∫ energy in center - radius..center + radius,
        weight energy * spectralKernel (energy - center) broadening) =
      value * (∫ offset in -radius..radius,
        spectralKernel offset broadening) := by
  have _hi (a b : ℝ) := (intervalIntegrable_spectralKernel a b broadening).const_mul value
  have _hshift := (intervalIntegrable_shifted_kernel (center - radius) (center + radius)
    center broadening).const_mul value
  calc
    (∫ energy in center - radius..center + radius,
        weight energy * spectralKernel (energy - center) broadening) =
        ∫ energy in center - radius..center + radius,
          value * spectralKernel (energy - center) broadening := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hweight] with energy hweight henergy
      rw [hweight (Set.uIoc_subset_uIcc henergy)]
    _ = ∫ offset in -radius..radius,
        value * spectralKernel offset broadening := by
      let f : ℝ → ℝ := fun offset => value * spectralKernel offset broadening
      have hshift := intervalIntegral.integral_comp_sub_right
        (a := center - radius) (b := center + radius) f center
      rw [show center - radius - center = -radius by ring,
        show center + radius - center = radius by ring] at hshift
      exact hshift
    _ = value * (∫ offset in -radius..radius,
        spectralKernel offset broadening) := by
      rw [intervalIntegral.integral_const_mul]

/-- Almost-everywhere constant weights inherit the `π` Lorentzian mass in the positive
zero-broadening limit. -/
theorem tendsto_integral_weight_mul_spectralKernel_of_ae_eq_const_on
    (weight : ℝ → ℝ) (center value radius : ℝ) (hradius : 0 < radius)
    (hweight : ∀ᵐ energy ∂(volume : Measure ℝ),
      energy ∈ Set.uIcc (center - radius) (center + radius) → weight energy = value) :
    Tendsto
      (fun broadening : ℝ =>
        ∫ energy in center - radius..center + radius,
          weight energy * spectralKernel (energy - center) broadening)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (value * Real.pi)) := by
  refine ((tendsto_integral_spectralKernel_symmetric radius hradius).const_mul value).congr' ?_
  filter_upwards with broadening
  exact (integral_weight_mul_spectralKernel_of_ae_eq_const_on
    weight center value radius broadening hweight).symm

end

end Lorentzian

/-!
## Radial quadratic Lorentzian calculus

These theorems belong to real analysis rather than to the transport namespace. They evaluate
model-independent radial integrals of the form

```text
∫ p dp / ((A - v² p²)² + B²).
```

For nonzero radial scale `v` and nonzero width `B`, Mathlib's substitution formula and
arctangent integral evaluate the finite-interval integral. For positive width, the same result
gives the convergent `pMax → +∞` limit and the scaled one-sided zero-width crossing limit. No Hamiltonian, disorder model, current vertex,
or transport normalization appears here.
-/

namespace Real

noncomputable section

open Filter MeasureTheory
open scoped Interval

/-- The radial quadratic energy coordinate has Jacobian `2 v² p`.
The substitution applies to any continuous normed-space-valued integrand and either
orientation of the finite radial interval. -/
theorem integral_radialQuadratic_smul_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [_complete : CompleteSpace E]
    (v A pMax : ℝ) (g : ℝ → E) (hg : Continuous g) :
    (∫ p in (0 : ℝ)..pMax, (2 * v ^ 2 * p) • g (v ^ 2 * p ^ 2 - A)) =
      ∫ u in -A..(v ^ 2 * pMax ^ 2 - A), g u := by
  have hderiv (p : ℝ) :
      HasDerivAt (fun q : ℝ => v ^ 2 * q ^ 2 - A) (2 * v ^ 2 * p) p := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((((hasDerivAt_id p).pow 2).const_mul (v ^ 2)).sub_const A)
  simpa only [Function.comp_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub] using
    (intervalIntegral.integral_deriv_smul_comp
      (a := (0 : ℝ)) (b := pMax) (f := fun p : ℝ => v ^ 2 * p ^ 2 - A)
      (f' := fun p : ℝ => 2 * v ^ 2 * p) (g := g)
      (fun p _ => hderiv p) (by fun_prop) hg)

private theorem intervalIntegrable_radialQuadraticLorentzian
    (v A B pMax : ℝ) (hB : B ≠ 0) :
    IntervalIntegrable (fun p => p / ((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2)) volume 0 pMax := by
  have hc : Continuous (fun p : ℝ => (A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2) := by fun_prop
  refine (continuous_id.div hc ?_).intervalIntegrable _ _
  intro x
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hB)).ne'

/-- Exact finite-interval value of the radial quadratic Lorentzian integral. This is a
quadratic change of variables followed by Mathlib's integral of `(B² + u²)⁻¹`. -/
theorem integral_radialQuadraticLorentzian_eq_arctan
    (v A B pMax : ℝ) (hvelocity : v ≠ 0) (hB : B ≠ 0) :
    (∫ p in (0 : ℝ)..pMax, p / ((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2)) =
      (2 * v ^ 2 * B)⁻¹ *
        (Real.arctan ((v ^ 2 * pMax ^ 2 - A) / B) + Real.arctan (A / B)) := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hvelocity
  have hden (u : ℝ) : B ^ 2 + u ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hB, sq_nonneg u]
  have hg : Continuous (fun u : ℝ => (B ^ 2 + u ^ 2)⁻¹) :=
    ((continuous_const.add (continuous_id.pow 2))).inv₀ hden
  have _hjac : IntervalIntegrable
      (fun p : ℝ => (B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2)⁻¹ * (2 * v ^ 2 * p))
      MeasureTheory.volume 0 pMax := by
    apply Continuous.intervalIntegrable
    exact (hg.comp (show Continuous (fun p : ℝ => v ^ 2 * p ^ 2 - A) by fun_prop)).mul
      (continuous_const.mul continuous_id)
  have _hsmul : IntervalIntegrable
      (fun p : ℝ => (2 * v ^ 2 * p) • (B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2)⁻¹)
      MeasureTheory.volume 0 pMax := by
    simpa only [smul_eq_mul, mul_comm (2 * v ^ 2 * _)] using _hjac
  have _hjac' := _hjac.const_mul (2 * v ^ 2)⁻¹
  have hsub :
      (∫ p in (0 : ℝ)..pMax,
        (B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2)⁻¹ * (2 * v ^ 2 * p)) =
      ∫ u in -A..(v ^ 2 * pMax ^ 2 - A), (B ^ 2 + u ^ 2)⁻¹ := by
    simpa only [smul_eq_mul, mul_comm (2 * v ^ 2 * _)] using
      (integral_radialQuadratic_smul_comp v A pMax
        (fun u : ℝ => (B ^ 2 + u ^ 2)⁻¹) hg)
  calc
    (∫ p in (0 : ℝ)..pMax, p / ((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2)) =
        (2 * v ^ 2)⁻¹ *
          (∫ p in (0 : ℝ)..pMax,
            (B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2)⁻¹ * (2 * v ^ 2 * p)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro p _
      change p / ((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2) =
        (2 * v ^ 2)⁻¹ * ((B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2)⁻¹ * (2 * v ^ 2 * p))
      rw [show (A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 =
        B ^ 2 + (v ^ 2 * p ^ 2 - A) ^ 2 by ring]
      field_simp [hv2, hden (v ^ 2 * p ^ 2 - A)]
    _ = (2 * v ^ 2)⁻¹ *
          (∫ u in -A..(v ^ 2 * pMax ^ 2 - A), (B ^ 2 + u ^ 2)⁻¹) := by
      rw [hsub]
    _ = (2 * v ^ 2 * B)⁻¹ *
          (Real.arctan ((v ^ 2 * pMax ^ 2 - A) / B) + Real.arctan (A / B)) := by
      rw [integral_inv_sq_add_sq hB]
      rw [show (-A) / B = -(A / B) by ring, Real.arctan_neg]
      field_simp [hv2, hB]
      ring

/-- If two continuously moving endpoints approach opposite sides of a resonance while a common
positive width tends to zero, their arctangent phase difference tends to `π`. -/
theorem tendsto_arctan_div_sub_arctan_div_nhdsGT_zero
    {ι : Type*} {l : Filter ι} {f g width : ι → ℝ} {a b : ℝ}
    (hf : Tendsto f l (nhds a)) (ha : 0 < a)
    (hg : Tendsto g l (nhds b)) (hb : b < 0)
    (hwidth : Tendsto width l (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto
      (fun x => Real.arctan (f x / width x) - Real.arctan (g x / width x))
      l (nhds Real.pi) := by
  have hpos :
      Tendsto (fun x => Real.arctan (f x / width x)) l (nhds (Real.pi / 2)) := by
    refine (tendsto_nhds_of_tendsto_nhdsWithin
        (Real.tendsto_arctan_atTop.comp
          (hf.pos_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hwidth)))).congr' ?_
    filter_upwards [hwidth.eventually self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply, div_eq_mul_inv]
  have hneg :
      Tendsto (fun x => Real.arctan (g x / width x)) l (nhds (-(Real.pi / 2))) := by
    refine (tendsto_nhds_of_tendsto_nhdsWithin
        (Real.tendsto_arctan_atBot.comp
          (hg.neg_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp hwidth)))).congr' ?_
    filter_upwards [hwidth.eventually self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply, div_eq_mul_inv]
  simpa only [show Real.pi / 2 - (-(Real.pi / 2)) = Real.pi by ring] using hpos.sub hneg

/-- A quadratic Lorentzian whose center approaches a value inside the fixed radial
cutoff has a finite scaled zero-width limit once its external scale cancels
the `1 / B` singularity. The outer-endpoint limit follows from center convergence. -/
theorem tendsto_scaled_integral_radialQuadraticLorentzian_nhdsGT_zero
    {ι : Type*} {l : Filter ι}
    (v pMax : ℝ) {center width scale : ι → ℝ} {a scaleLimit : ℝ}
    (hvelocity : v ≠ 0)
    (hcenter0 : Tendsto center l (nhds a)) (ha : 0 < a)
    (hcross : a - v ^ 2 * pMax ^ 2 < 0)
    (hwidth : Tendsto width l (nhdsWithin 0 (Set.Ioi 0)))
    (hscale : Tendsto (fun x => scale x * (2 * v ^ 2 * width x)⁻¹) l
      (nhds scaleLimit)) :
    Tendsto
      (fun x => scale x *
        ∫ p in (0 : ℝ)..pMax,
          p / ((center x - v ^ 2 * p ^ 2) ^ 2 + width x ^ 2))
      l (nhds (scaleLimit * Real.pi)) := by
  have hcenterMax :
      Tendsto (fun x => center x - v ^ 2 * pMax ^ 2) l
        (nhds (a - v ^ 2 * pMax ^ 2)) :=
    hcenter0.sub tendsto_const_nhds
  have hphase := tendsto_arctan_div_sub_arctan_div_nhdsGT_zero
    hcenter0 ha hcenterMax hcross hwidth
  apply Tendsto.congr' ?_ (hscale.mul hphase)
  filter_upwards [hwidth.eventually self_mem_nhdsWithin] with x hwidthPos
  rw [integral_radialQuadraticLorentzian_eq_arctan
    v (center x) (width x) pMax hvelocity (ne_of_gt hwidthPos)]
  rw [show
      (v ^ 2 * pMax ^ 2 - center x) / width x =
        -((center x - v ^ 2 * pMax ^ 2) / width x) by ring,
    Real.arctan_neg]
  ring

/-- For nonzero radial scale and positive width, the radial quadratic Lorentzian integral converges
as the upper cutoff tends to `+∞`. -/
theorem tendsto_integral_radialQuadraticLorentzian_atTop
    (v A B : ℝ) (hvelocity : v ≠ 0) (hB : 0 < B) :
    Tendsto
      (fun pMax : ℝ =>
        ∫ p in (0 : ℝ)..pMax, p / ((A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2))
      atTop
      (nhds
        ((2 * v ^ 2 * B)⁻¹ *
          (Real.pi / 2 + Real.arctan (A / B)))) := by
  have harg : Tendsto (fun p : ℝ => (v ^ 2 * p ^ 2 - A) / B) atTop atTop := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hvelocity
    have hp2 : Tendsto (fun p : ℝ => p ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have hlead : Tendsto (fun p : ℝ => v ^ 2 * p ^ 2) atTop atTop :=
      hp2.const_mul_atTop hv2
    have hshift0 := tendsto_atTop_add_const_right atTop (-A) hlead
    have hshift : Tendsto (fun p : ℝ => v ^ 2 * p ^ 2 - A) atTop atTop := by
      simpa [sub_eq_add_neg] using hshift0
    exact hshift.atTop_div_const hB
  have harctan :
      Tendsto
        (fun pMax : ℝ => Real.arctan ((v ^ 2 * pMax ^ 2 - A) / B))
        atTop (nhds (Real.pi / 2)) := by
    simpa [Function.comp_def] using
      (Real.tendsto_arctan_atTop.comp harg).mono_right inf_le_left
  have hsum := harctan.add
    (tendsto_const_nhds : Tendsto (fun _pMax : ℝ => Real.arctan (A / B))
      atTop (nhds (Real.arctan (A / B))))
  refine ((tendsto_const_nhds : Tendsto (fun _pMax : ℝ => (2 * v ^ 2 * B)⁻¹)
    atTop (nhds ((2 * v ^ 2 * B)⁻¹))).mul hsum).congr' ?_
  exact Eventually.of_forall fun pMax =>
    (integral_radialQuadraticLorentzian_eq_arctan
      v A B pMax hvelocity (ne_of_gt hB)).symm

end

end Real
