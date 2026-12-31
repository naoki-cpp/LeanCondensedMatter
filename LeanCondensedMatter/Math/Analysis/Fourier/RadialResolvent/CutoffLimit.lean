import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.IntegrationByParts
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.TailEstimates
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Radial Fourier cutoff limit

At fixed spectral parameter and nonzero separation, split the integral into a bounded
interval, its endpoint term and an absolutely integrable tail after integration by parts.
The split point is auxiliary. This is an ordinary improper limit, not a subtraction
of divergences or a limit with a cutoff-dependent spectral parameter.
-/

namespace RadialResolvent

noncomputable section

open MeasureTheory
open PolarRadialKernels
open scoped Interval

/-- A nonreal center avoids the whole radial spectrum. -/
theorem radialDenominator_ne (v : ℝ) {center : ℂ} (h : center.im ≠ 0) (p : ℝ) :
    center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
  sub_ofReal_ne_zero center h _

theorem continuous_fourierIntegrand (v c : ℝ) (center : ℂ)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) := by
  exact (Complex.continuous_ofReal.mul ((continuous_polarFourierAngularKernel 0).comp
    (continuous_id.mul continuous_const))).mul (Continuous.inv₀ (by fun_prop) hden)

/-- Once there are no poles, the tail can start at any finite split point. -/
theorem integrableOn_fourierRemainder_of_ne (v c a : ℝ) (center : ℂ) (hv : v ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntegrableOn (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2)) (Set.Ioi a) := by
  let R := max (1 : ℝ) (2 * ‖center‖ / v ^ 2)
  have ht := integrableOn_fourierRemainder v c R center hv le_rfl
  have hc : Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
      ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
        (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2)) := by
    fun_prop (disch := exact hden _)
  apply ((hc.integrableOn_Icc (a := a) (b := R)).union ht).mono_set
  intro p hp
  exact (le_or_gt p R).imp (fun h => ⟨(Set.mem_Ioi.mp hp).le, h⟩) id

/-- The exact split-integral value obtained by integrating the oscillatory
zeroth harmonic from zero to an auxiliary scale and integrating the first harmonic tail
by parts. The UV remainder is absolutely integrable under the hypotheses
of the corresponding convergence theorem. -/
def splitIntegral
    (v c a : ℝ) (center : ℂ) (hv : v ≠ 0) (_hc : c ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) : ℂ :=
  have _hi := (continuous_fourierIntegrand v c center hden).intervalIntegrable
    (μ := volume) 0 a
  have _ht := integrableOn_fourierRemainder_of_ne v c a center hv hden
  (∫ p in (0 : ℝ)..a,
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
        (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) +
    ((-((a : ℂ) * polarFourierAngularKernel 1 (a * c) *
        (center - ((v ^ 2 * a ^ 2 : ℝ) : ℂ))⁻¹) -
      ∫ p in Set.Ioi a,
        (p : ℂ) * polarFourierAngularKernel 1 (p * c) *
          ((2 : ℂ) * (v : ℂ) ^ 2 * (p : ℂ) *
            (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ ^ 2)) /
      (Complex.I * (c : ℂ)))

/-- The split-integral expression is exactly the cutoff limit of the
original zeroth-harmonic radial Fourier integral, with no missing endpoint term.
A genuine UV-integrability proof for the first-harmonic remainder and the
vanishing first-harmonic boundary term are both consumed here. -/
theorem tendsto_fourierIntegral_splitIntegral
    (v c a : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0)
    (hden : ∀ p : ℝ, (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0)
    (ha : max (1 : ℝ) (2 * ‖center‖ / v ^ 2) ≤ a) :
    Filter.Tendsto
      (fun b : ℝ => ∫ p in (0 : ℝ)..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
          ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹)
      Filter.atTop (nhds
        (splitIntegral v c a center hv hc hden)) := by
  let f : ℝ → ℂ := fun p =>
    (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
      ((center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))⁻¹
  have htail :=
    tendsto_fourierTail_of_integrableOn
      v c a center hc (fun p _ => hden p)
      (integrableOn_fourierRemainder
        v c a center hv ha)
      (tendsto_firstHarmonicBoundary_zero v c center hv).2
  have hf : Continuous f := continuous_fourierIntegrand v c center hden
  refine (htail.const_add (∫ p in (0 : ℝ)..a, f p)).congr' ?_
  exact Filter.Eventually.of_forall fun b =>
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)

/-- The auxiliary splitting scale does not affect the UV split integral:
both expressions are limits of the same cutoff Fourier integral. -/
theorem splitIntegral_eq_of_cutoffs
    (v c a b : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0)
    (ha : max (1 : ℝ) (2 * ‖center‖ / v ^ 2) ≤ a)
    (hb : max (1 : ℝ) (2 * ‖center‖ / v ^ 2) ≤ b) :
    splitIntegral v c a center hv hc hden =
      splitIntegral v c b center hv hc hden := by
  exact tendsto_nhds_unique
    (tendsto_fourierIntegral_splitIntegral
      v c a center hv hc hden ha)
    (tendsto_fourierIntegral_splitIntegral
      v c b center hv hc hden hb)

/-- A canonical split-integral choice of scale, at the proved
quadratic-dominance threshold. The resulting value does not depend
on any other valid splitting scale. -/
def fourierTransform
    (v c : ℝ) (center : ℂ) (hv : v ≠ 0) (hc : c ≠ 0)
    (hden : ∀ p : ℝ, center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) : ℂ :=
  splitIntegral
    v c (max (1 : ℝ) (2 * ‖center‖ / v ^ 2)) center hv hc hden

/-- The canonical UV Fourier value is the nonreal-center
split-integral limit, without choosing a square-root branch. -/
theorem tendsto_fourierIntegral
    (v c : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0) (hcenter : center.im ≠ 0) :
    Filter.Tendsto
      (fun b : ℝ => ∫ p in (0 : ℝ)..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
          (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
      Filter.atTop (nhds (fourierTransform v c center hv hc (radialDenominator_ne v hcenter))) := by
  have hden (p : ℝ) := sub_ofReal_ne_zero center hcenter (v ^ 2 * p ^ 2)
  unfold fourierTransform
  exact tendsto_fourierIntegral_splitIntegral
    v c (max (1 : ℝ) (2 * ‖center‖ / v ^ 2)) center hv hc hden le_rfl

/-- Evenness is inherited from the finite-cutoff angular kernel, without
a choice of square-root branch or a joint limit. -/
theorem fourierTransform_neg
    (v c : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0) (hcenter : center.im ≠ 0) :
    fourierTransform v (-c) center hv (neg_ne_zero.mpr hc) (radialDenominator_ne v hcenter) =
      fourierTransform v c center hv hc (radialDenominator_ne v hcenter) := by
  have hneg := tendsto_fourierIntegral
    v (-c) center hv (neg_ne_zero.mpr hc) hcenter
  have hpos := tendsto_fourierIntegral
    v c center hv hc hcenter
  refine tendsto_nhds_unique (hneg.congr' ?_) hpos
  exact Filter.Eventually.of_forall fun b => by
    simp only [mul_neg, polarFourierAngularKernel_neg, pow_zero, one_mul]

open scoped ComplexConjugate

/-- Each finite-cutoff Fourier integral conjugates under conjugation
of its quadratic spectral center. -/
private theorem fourierIntegral_conj
    (v c b : ℝ) (center : ℂ) (hcenter : center.im ≠ 0) :
    conj (∫ p in (0 : ℝ)..b,
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
        (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      ∫ p in (0 : ℝ)..b,
        (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
          (conj center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ := by
  have _hcc : (conj center).im ≠ 0 := by simpa using hcenter
  have _hf := continuous_fourierIntegrand v c center (radialDenominator_ne v hcenter)
  have _hg := continuous_fourierIntegrand v c _ (radialDenominator_ne v _hcc)
  have _hconj : IntervalIntegrable (fun p : ℝ => conj ((p : ℂ) *
      polarFourierAngularKernel 0 (p * c) * (center - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹))
      volume 0 b := (Complex.continuous_conj.comp _hf).intervalIntegrable 0 b
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [map_mul, Complex.conj_inv, Complex.conj_ofReal,
    polarFourierAngularKernel_conj, pow_zero, one_mul, map_sub]

/-- The center-only UV value conjugates under Z ↦ conj Z, using
the symmetry of its finite-cutoff Fourier integrals. -/
theorem fourierTransform_conj
    (v c : ℝ) (center : ℂ)
    (hv : v ≠ 0) (hc : c ≠ 0) (hcenter : center.im ≠ 0) :
    conj (fourierTransform v c center hv hc (radialDenominator_ne v hcenter)) =
      fourierTransform v c (conj center) hv hc (radialDenominator_ne v
        (by rw [Complex.conj_im]; exact neg_ne_zero.mpr hcenter)) := by
  have hcenterStar : (conj center).im ≠ 0 := by
    rw [Complex.conj_im]
    exact neg_ne_zero.mpr hcenter
  have hret := tendsto_fourierIntegral
    v c center hv hc hcenter
  have hadv := tendsto_fourierIntegral
    v c (conj center) hv hc hcenterStar
  have hconj := (Complex.continuous_conj.tendsto _).comp hret
  exact tendsto_nhds_unique
    (hconj.congr' (Filter.Eventually.of_forall fun b =>
      fourierIntegral_conj v c b center hcenter)) hadv

end

end RadialResolvent
