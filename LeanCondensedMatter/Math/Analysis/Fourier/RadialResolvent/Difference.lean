import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import Mathlib.Algebra.Field.Basic
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Derivative
import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Resolvent difference of the unit-velocity Fourier UV Green function

For nonzero real-space separation, the single-center Fourier–Hankel
integral is already absolutely convergent by the classical decay
`J₀(pc) = O(p⁻¹ᐟ²)` (DLMF 10.17.3), though that Bessel asymptotic is not formalized
here. At zero separation, the single-center UV integral instead has
a logarithmic divergence. Taking a difference of two nonreal spectral
centers cancels the leading `p⁻²` resolvent contribution and gives
a `p⁻³` majorant after the radial measure, using only the uniform
bound on the full-angle Fourier kernel. Thus the difference kernel
is absolutely integrable even at zero separation, without assuming
any Bessel asymptotics. This is a Stieltjes-transform route toward
the outstanding upper-half-plane Fourier–Hankel identity.

Here we prove the exact two-resolvent identity at every finite cutoff,
the explicit UV norm bound, genuine absolute integrability on the
positive half-line, and equality with the difference of the existing
proven UV values. No Hankel evaluation is assumed.
-/

namespace RadialResolvent

noncomputable section

open PolarRadialKernels
open MeasureTheory
open scoped Interval

/-- The absolutely-decaying two-resolvent kernel that occurs in
the spectral difference of two unit-velocity radial Green functions. -/
def resolventProductKernel
    (c : ℝ) (s t : ℂ) (hs : s.im ≠ 0) (ht : t.im ≠ 0) (p : ℝ) : ℂ :=
  have _hs := sub_ofReal_ne_zero s hs (p ^ 2)
  have _ht := sub_ofReal_ne_zero t ht (p ^ 2)
  (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
    ((s - ((p ^ 2 : ℝ) : ℂ))⁻¹ *
      (t - ((p ^ 2 : ℝ) : ℂ))⁻¹)

private theorem continuous_radialWeight (c : ℝ) :
    Continuous (fun p : ℝ => (p : ℂ) * polarFourierAngularKernel 0 (p * c)) :=
  (Complex.continuous_ofReal.comp continuous_id).mul
    ((continuous_polarFourierAngularKernel 0).comp (continuous_id.mul continuous_const))

private theorem continuous_unitResolvent (s : ℂ) (hs : s.im ≠ 0) :
    Continuous (fun p : ℝ => (s - ((p ^ 2 : ℝ) : ℂ))⁻¹) := by
  have hden : Continuous (fun p : ℝ => s - ((p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact hden.inv₀ (fun p => sub_ofReal_ne_zero s hs (p ^ 2))

private theorem continuous_resolventProductKernel (c : ℝ) (s t : ℂ)
    (hs : s.im ≠ 0) (ht : t.im ≠ 0) :
    Continuous (resolventProductKernel c s t hs ht) :=
  (continuous_radialWeight c).fun_mul
    ((continuous_unitResolvent s hs).mul (continuous_unitResolvent t ht))

/-- The finite-cutoff radial Fourier resolvent difference is exactly
a two-denominator integral, with no limit or distributional prescription. -/
theorem fourierIntegral_sub
    (c b : ℝ) (s t : ℂ) (hs : s.im ≠ 0) (ht : t.im ≠ 0) :
    (∫ p in (0 : ℝ)..b,
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
        (s - ((p ^ 2 : ℝ) : ℂ))⁻¹) -
    (∫ p in (0 : ℝ)..b,
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
        (t - ((p ^ 2 : ℝ) : ℂ))⁻¹) =
      (t - s) *
        (∫ p in (0 : ℝ)..b,
          resolventProductKernel c s t hs ht p) := by
  have _hc := continuous_resolventProductKernel c s t hs ht
  have _hprod := (continuous_radialWeight c).fun_mul
    ((continuous_unitResolvent s hs).fun_mul (continuous_unitResolvent t ht))
  have _hdiff := (continuous_radialWeight c).fun_mul
    ((continuous_unitResolvent s hs).fun_sub (continuous_unitResolvent t ht))
  have hi (u : ℂ) (hu : u.im ≠ 0) : IntervalIntegrable
      (fun p => (p : ℂ) * polarFourierAngularKernel 0 (p * c) * (u - ((p ^ 2 : ℝ) : ℂ))⁻¹)
      volume 0 b :=
    ((continuous_radialWeight c).fun_mul (continuous_unitResolvent u hu)).intervalIntegrable 0 b
  rw [← intervalIntegral.integral_sub (hi s hs) (hi t ht)]
  simp_rw [← mul_sub]
  exact (center_sub_mul_integral_inv_mul s t 0 b (fun p => ((p ^ 2 : ℝ) : ℂ))
    (fun p => (p : ℂ) * polarFourierAngularKernel 0 (p * c))
    (by fun_prop) ((continuous_radialWeight c).intervalIntegrable 0 b)
    (fun p => sub_ofReal_ne_zero s hs (p ^ 2)) (fun p => sub_ofReal_ne_zero t ht (p ^ 2))).symm

/-- The already-proved Fourier UV limits show that the
difference of two centers converges to a *single* two-resolvent integral
with the exact spectral difference prefactor.

A separate absolute-integrability argument is needed to identify the
right side with a Lebesgue integral over `Set.Ioi 0`. -/
theorem tendsto_integral_resolventProductKernel_mul_sub
    (c : ℝ) (s t : ℂ)
    (hc : c ≠ 0) (hs : s.im ≠ 0) (ht : t.im ≠ 0) :
    Filter.Tendsto
      (fun b : ℝ =>
        (t - s) *
          (∫ p in (0 : ℝ)..b,
            resolventProductKernel c s t hs ht p))
      Filter.atTop
      (nhds (fourierTransform 1 c s one_ne_zero hc (radialDenominator_ne 1 hs) -
        fourierTransform 1 c t one_ne_zero hc (radialDenominator_ne 1 ht))) := by
  have _hc := continuous_resolventProductKernel c s t hs ht
  have hu (u : ℂ) (hu : u.im ≠ 0) :=
    (continuous_radialWeight c).fun_mul (continuous_unitResolvent u hu)
  have _hunit (u : ℂ) (h : u.im ≠ 0) : Continuous (fun p : ℝ =>
      (p : ℂ) * polarFourierAngularKernel 0 (p * c) * (u - ((1 ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) := by
    simpa only [one_pow, one_mul] using hu u h
  have hUVs :
      Filter.Tendsto
        (fun b : ℝ => ∫ p in (0 : ℝ)..b,
          (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
            (s - ((p ^ 2 : ℝ) : ℂ))⁻¹)
        Filter.atTop (nhds (fourierTransform 1 c s one_ne_zero hc (radialDenominator_ne 1 hs))) := by
    simpa only [one_pow, one_mul] using
      (tendsto_fourierIntegral
        1 c s (by norm_num) hc hs)
  have hUVt :
      Filter.Tendsto
        (fun b : ℝ => ∫ p in (0 : ℝ)..b,
          (p : ℂ) * polarFourierAngularKernel 0 (p * c) *
            (t - ((p ^ 2 : ℝ) : ℂ))⁻¹)
        Filter.atTop (nhds (fourierTransform 1 c t one_ne_zero hc (radialDenominator_ne 1 ht))) := by
    simpa only [one_pow, one_mul] using
      (tendsto_fourierIntegral
        1 c t (by norm_num) hc ht)
  exact (hUVs.sub hUVt).congr'
    (Filter.Eventually.of_forall fun b =>
      fourierIntegral_sub c b s t hs ht)

/-- On the ultraviolet half-line the two-center resolvent difference
decays like `p⁻³`, including the radial Jacobian. No asymptotic
expansion of Bessel functions is needed: the full-angle Fourier
kernel is uniformly bounded by `2π`. -/
theorem norm_resolventProductKernel_le
    (c p : ℝ) (s t : ℂ) (hs : s.im ≠ 0) (ht : t.im ≠ 0)
    (hp : max (max 1 (2 * ‖s‖)) (max 1 (2 * ‖t‖)) ≤ p) :
    ‖resolventProductKernel c s t hs ht p‖ ≤
      (8 * Real.pi) * p ^ (-3 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p :=
    ((le_max_left (1 : ℝ) (2 * ‖s‖)).trans
      (le_max_left (max 1 (2 * ‖s‖)) (max 1 (2 * ‖t‖)))).trans hp
  have hp0 : 0 < p := by linarith
  have hsBound :
      ‖(s - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ ≤ (p ^ 2 / 2)⁻¹ := by
    simpa only [one_pow, one_mul, div_one] using
      (norm_inv_le_inv_half_sq
        1 p s (by norm_num) (by
          simpa only [one_pow, div_one] using
            ((le_max_left (max 1 (2 * ‖s‖))
              (max 1 (2 * ‖t‖))).trans hp)))
  have htBound :
      ‖(t - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ ≤ (p ^ 2 / 2)⁻¹ := by
    simpa only [one_pow, one_mul, div_one] using
      (norm_inv_le_inv_half_sq
        1 p t (by norm_num) (by
          simpa only [one_pow, div_one] using
            ((le_max_right (max 1 (2 * ‖s‖))
              (max 1 (2 * ‖t‖))).trans hp)))
  have hK := (polarFourierAngularKernel_norm_le 0) (p * c)
  have hnorm :
      ‖resolventProductKernel c s t hs ht p‖ =
        p * ‖polarFourierAngularKernel 0 (p * c)‖ *
          ‖(s - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ *
          ‖(t - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ := by
    simp only [resolventProductKernel,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]
    ring
  rw [hnorm]
  calc
    p * ‖polarFourierAngularKernel 0 (p * c)‖ *
        ‖(s - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ *
        ‖(t - ((p ^ 2 : ℝ) : ℂ))⁻¹‖ ≤
      p * (2 * Real.pi) * (p ^ 2 / 2)⁻¹ * (p ^ 2 / 2)⁻¹ := by
        gcongr
    _ = (8 * Real.pi) / p ^ 3 := by
      field_simp [ne_of_gt hp0]
      ring
    _ = (8 * Real.pi) * p ^ (-3 : ℝ) := by
      simp only [Real.rpow_neg hp0.le, Real.rpow_ofNat, div_eq_mul_inv]

/-- The two-resolvent spectral-difference kernel is genuinely Bochner
integrable over all positive momenta, including at zero separation.
Unlike a proof for a single center at nonzero separation, this proof
needs no Bessel asymptotic: the angular-kernel bound gives a `p⁻³`
majorant after cancellation of the leading resolvent term. -/
theorem integrableOn_resolventProductKernel
    (c : ℝ) (s t : ℂ) (hs : s.im ≠ 0) (ht : t.im ≠ 0) :
    IntegrableOn
      (resolventProductKernel c s t hs ht)
      (Set.Ioi (0 : ℝ)) := by
  let a : ℝ := max (max 1 (2 * ‖s‖)) (max 1 (2 * ‖t‖))
  have ha1 : (1 : ℝ) ≤ a := by
    dsimp [a]
    exact (le_max_left (1 : ℝ) (2 * ‖s‖)).trans
      (le_max_left (max 1 (2 * ‖s‖)) (max 1 (2 * ‖t‖)))
  have ha0 : (0 : ℝ) < a := by linarith
  have hcont := continuous_resolventProductKernel c s t hs ht
  have hnear : IntegrableOn
      (resolventProductKernel c s t hs ht)
      (Set.Ioc 0 a) := hcont.integrableOn_Ioc
  have hpow : IntegrableOn (fun p : ℝ => p ^ (-3 : ℝ)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha0
  have hmajor :
      IntegrableOn (fun p : ℝ => (8 * Real.pi) * p ^ (-3 : ℝ))
        (Set.Ioi a) := hpow.const_mul _
  have htail : IntegrableOn
      (resolventProductKernel c s t hs ht)
      (Set.Ioi a) := by
    apply hmajor.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact norm_resolventProductKernel_le
      c p s t hs ht (by simpa only [a] using (le_of_lt hp))
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha0.le]
  exact hnear.union htail

/-- The center difference of the ultraviolet Fourier Green functions
is a single **absolutely convergent** complex Lebesgue integral.
The proof uses a finite-cutoff resolvent identity and uniqueness
of the two already established spectral-center UV limits.
The assumption `c ≠ 0` is needed for those single-center UV limit
theorems, not for integrability of the difference kernel.
The two nonreal spectral centers may lie in opposite half-planes.
Matching an outgoing Hankel candidate should first restrict both
centers to the upper half-plane; the lower half-plane requires
Schwarz reflection. The individual Fourier–Hankel transform
remains unproved. -/
theorem fourierTransform_sub_eq_integral
    (c : ℝ) (s t : ℂ)
    (hc : c ≠ 0) (hs : s.im ≠ 0) (ht : t.im ≠ 0) :
    fourierTransform 1 c s one_ne_zero hc (radialDenominator_ne 1 hs) -
      fourierTransform 1 c t one_ne_zero hc (radialDenominator_ne 1 ht) =
        (t - s) *
          (∫ p in Set.Ioi (0 : ℝ),
            resolventProductKernel c s t hs ht p) := by
  have _hc := continuous_resolventProductKernel c s t hs ht
  have hint := integrableOn_resolventProductKernel c s t hs ht
  have habs :
      Filter.Tendsto
        (fun b : ℝ =>
          (t - s) * (∫ p in (0 : ℝ)..b,
            resolventProductKernel c s t hs ht p))
        Filter.atTop
        (nhds ((t - s) * (∫ p in Set.Ioi (0 : ℝ),
          resolventProductKernel c s t hs ht p))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id).const_mul _
  exact tendsto_nhds_unique
    (tendsto_integral_resolventProductKernel_mul_sub c s t hc hs ht)
    habs

end

end RadialResolvent
