import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.Analysis.Lorentzian.SingleResolvent
import Mathlib.Topology.UniformSpace.UniformConvergence

set_option linter.style.header false

/-!
# On-shell subtraction on a radial disk

A single retarded or advanced resolvent has a nonzero shell contribution even
though its square-root-disorder-weighted absolute integral can tend to zero.
Subtract the numerator at the clean shell before taking the limit. The
constant channel is evaluated by the logarithmic primitive; the remainder
is an ordinary integral of a continuous divided difference. The cutoff is
fixed throughout.
-/

namespace RadialResolvent

open MeasureTheory Filter
noncomputable section

private theorem tendsto_log_sub_endpoint {ι : Type*} {l : Filter ι} (z : ι → ℂ)
    (a X : ℝ) (ha : 0 < a) (hx : a < X) (hz : Tendsto z l (nhds (a : ℂ)))
    (upper : Bool) (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0) :
    Tendsto (fun q => Complex.log (z q - (X : ℂ)) - Complex.log (z q)) l
      (nhds (Complex.mk (Real.log (X - a) - Real.log a)
        (if upper then Real.pi else -Real.pi))) := by
  have hd := hz.sub_const (X : ℂ)
  have hre : ((a : ℂ) - X).re < 0 := by simpa using sub_neg.mpr hx
  have him : ((a : ℂ) - X).im = 0 := by simp
  have hn : (a : ℂ) - X ≠ 0 := by intro h; simp [h] at hre
  have harg : Tendsto (fun q => (z q - (X : ℂ)).arg) l
      (nhds (if upper then Real.pi else -Real.pi)) := by
    cases upper with
    | true =>
      apply (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp
      apply tendsto_nhdsWithin_iff.mpr ⟨hd, ?_⟩
      filter_upwards [hs] with q hq
      simpa using le_of_lt hq
    | false =>
      apply (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp
      apply tendsto_nhdsWithin_iff.mpr ⟨hd, ?_⟩
      filter_upwards [hs] with q hq
      simpa using hq
  have hlog : Tendsto (fun q => Complex.log (z q - (X : ℂ))) l
      (nhds (Complex.mk (Real.log (X - a)) (if upper then Real.pi else -Real.pi))) := by
    have e : ‖(a : ℂ) - X‖ = X - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx)]
      ring
    have hr := hd.norm.log (norm_ne_zero_iff.mpr hn)
    rw [e] at hr
    have he (x y : ℝ) : (x : ℂ) + (y : ℂ) * Complex.I = Complex.mk x y := by apply Complex.ext <;> simp
    rw [← he]
    exact hr.ofReal.add (harg.ofReal.mul_const Complex.I)
  have h0 := (continuousAt_clog (show (a : ℂ) ∈ Complex.slitPlane from
    Complex.mem_slitPlane_iff.mpr (Or.inl ha))).tendsto.comp hz
  have hf := hlog.sub h0
  rw [← Complex.ofReal_log ha.le] at hf
  have hsub (x y t : ℝ) : Complex.mk x y - (t : ℂ) = Complex.mk (x - t) y := by
    apply Complex.ext <;> simp
  rw [hsub] at hf
  exact hf

private theorem eventually_nonreal {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    {upper : Bool} (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0) :
    ∀ᶠ q in l, (z q).im ≠ 0 := by
  refine hs.mono ?_
  intro q hq
  cases upper with
  | false => exact LT.lt.ne hq
  | true => exact LT.lt.ne' hq

private theorem intervalIntegrable_subtracted (v P a : ℝ) (z f₀ : ℂ) (H : ℝ → ℂ)
    (hH : Continuous H) (hz : z.im ≠ 0) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
      volume 0 P := by
  have hd : Continuous (fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hn : Continuous (fun p : ℝ =>
      (p : ℂ) * (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p)) := by fun_prop
  exact (hn.mul (hd.inv₀ fun _ => sub_ofReal_ne_zero z hz _)).intervalIntegrable _ _

/-- Upper/lower hard-cutoff boundary of the constant radial numerator for
any path whose pole center approaches an interior shell from the stated
half-plane. Its imaginary part has the sign opposite the incoming width. -/
theorem tendsto_integral_radial_constant_interior {ι : Type*} {l : Filter ι}
    (v P a : ℝ) (z : ι → ℂ) (hv : v ≠ 0) (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2)
    (hz : Tendsto z l (nhds (a : ℂ))) (upper : Bool)
    (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0) :
    Tendsto (fun q => ∫ p in (0 : ℝ)..P,
      (p : ℂ) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) l
      (nhds (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a)
          (if upper then Real.pi else -Real.pi))) := by
  apply ((tendsto_log_sub_endpoint z a _ ha hcut hz upper hs).const_mul _).congr'
  refine (eventually_nonreal hs).mono ?_
  intro q hi
  have hd : Continuous (fun p : ℝ => z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have _hi : IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) volume 0 P :=
    (Complex.continuous_ofReal.mul (hd.inv₀ fun _ => sub_ofReal_ne_zero _ hi _)).intervalIntegrable _ _
  dsimp only
  simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero, sub_zero] using
    (integral_eq_log v P (z q) hv hi).symm

private theorem integral_radial_subtracted_eq (v P a : ℝ) (z f₀ : ℂ) (H : ℝ → ℂ)
    (hH : Continuous H) (hq : ∀ p : ℝ, z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    let D (p : ℝ) := z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
    f₀ * (∫ p in (0 : ℝ)..P, (p : ℂ) * (D p)⁻¹) - (∫ p in (0 : ℝ)..P, (p : ℂ) * H p) +
      (z - a) * (∫ p in (0 : ℝ)..P, (p : ℂ) * H p * (D p)⁻¹) =
      ∫ p in (0 : ℝ)..P, (p : ℂ) * (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (D p)⁻¹ := by
  intro D
  have hDc : Continuous D := by dsimp [D]; fun_prop
  let k (p : ℝ) := (p : ℂ) * (D p)⁻¹
  let b (p : ℝ) := (p : ℂ) * H p
  have _hfull : IntervalIntegrable (fun p : ℝ =>
      (p : ℂ) * (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (D p)⁻¹) volume 0 P :=
    (Continuous.mul (by fun_prop) (hDc.inv₀ hq)).intervalIntegrable _ _
  have hk : Continuous k := Complex.continuous_ofReal.mul (hDc.inv₀ hq)
  have hb : Continuous b := Complex.continuous_ofReal.mul hH
  have hi : IntervalIntegrable (fun p => f₀ * k p - b p) volume 0 P :=
    ((hk.const_mul f₀).sub hb).intervalIntegrable 0 P
  have hj : IntervalIntegrable (fun p => (z - a) * (b p * (D p)⁻¹)) volume 0 P :=
    ((hb.mul (hDc.inv₀ hq)).const_mul (z - a)).intervalIntegrable 0 P
  change f₀ * (∫ p in (0 : ℝ)..P, k p) - (∫ p in (0 : ℝ)..P, b p) +
    (z - a) * (∫ p in (0 : ℝ)..P, b p * (D p)⁻¹) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hk.const_mul f₀).intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    ← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp [k, b, D]
  have hn := hq p
  dsimp [D] at hn
  field_simp [hn]
  ring

private theorem intervalIntegrable_radial_pair (v P : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    IntervalIntegrable (fun p : ℝ => p / Complex.normSq (z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))
      volume 0 P := by
  have hd : Continuous (fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact (continuous_id.div (Complex.continuous_normSq.comp hd)
    (fun p => (Complex.normSq_pos.mpr (sub_ofReal_ne_zero z hz _)).ne')).intervalIntegrable 0 P

/-- Shell subtraction is uniform over any collection of test functions with common
bounds for their on-shell values and divided differences. -/
theorem tendstoUniformlyOn_integral_radial_subtracted {ι U : Type*} {l : Filter ι} (S : Set U)
    (v P a : ℝ) (z : ι → ℂ) (w : ι → ℝ) (hv : v ≠ 0) (hP : 0 ≤ P)
    (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2) (hz : Tendsto z l (nhds (a : ℂ)))
    (upper : Bool) (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0)
    (hw : Tendsto w l (nhdsWithin 0 (Set.Ioi 0)))
    (C : ℝ) (hC : ∀ᶠ q in l, ‖z q - a‖ ≤ C * √(w q))
    (hM : l.IsBoundedUnder (· ≤ ·) fun q => w q *
      (∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))))
    (f₀ : U → ℂ) (H : U → ℝ → ℂ) (hH : ∀ u ∈ S, Continuous (H u))
    (L K : ℝ) (hL : ∀ u ∈ S, ‖f₀ u‖ ≤ L) (hK : ∀ u ∈ S, ∀ p ∈ Set.Icc 0 P, ‖H u p‖ ≤ K) :
    have _hfull : ∀ᶠ q in l, ∀ u ∈ S, IntervalIntegrable (fun p : ℝ => (p : ℂ) *
        (f₀ u + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H u p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
        volume 0 P :=
      (eventually_nonreal hs).mono fun q hq u hu =>
        intervalIntegrable_subtracted v P a (z q) (f₀ u) (H u) (hH u hu) hq
    let I := -(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
      Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a)
        (if upper then Real.pi else -Real.pi)
    TendstoUniformlyOn (fun q u => ∫ p in (0 : ℝ)..P, (p : ℂ) *
      (f₀ u + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H u p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
      (fun u => f₀ u * I - ∫ p in (0 : ℝ)..P, (p : ℂ) * H u p) l S := by
  intro hfull I
  let D q (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have hd : ∀ᶠ q in l, ∀ p, D q p ≠ 0 :=
    (eventually_nonreal hs).mono fun q hq _ => sub_ofReal_ne_zero _ hq _
  have hsmall := Lorentzian.tendsto_sqrt_mul_radialSingleResolvent_of_bounded_shell
    v P w z hv hP hw hd hM
  have hDc (q : ι) : Continuous (D q) := by dsimp [D]; fun_prop
  let B (q : ι) (u : U) (hu : u ∈ S) (hq : ∀ p, D q p ≠ 0) :=
    have _hi : IntervalIntegrable (fun p : ℝ => (p : ℂ) * H u p * (D q p)⁻¹) volume 0 P :=
      ((Complex.continuous_ofReal.mul (hH u hu)).mul ((hDc q).inv₀ hq)).intervalIntegrable _ _
    ∫ p in (0 : ℝ)..P, (p : ℂ) * H u p * (D q p)⁻¹
  have hB (q : ι) (u) (hu : u ∈ S) (hq : ∀ p, D q p ≠ 0) :
      ‖B q u hu hq‖ ≤ K * (∫ p in (0 : ℝ)..P, p / ‖D q p‖) := by
    have hiK : IntervalIntegrable (fun p : ℝ => K * (p / ‖D q p‖)) volume 0 P :=
      ((continuous_id.div (hDc q).norm
        (fun p => norm_ne_zero_iff.mpr (hq p))).const_mul K).intervalIntegrable _ _
    rw [show K * (∫ p in (0 : ℝ)..P, p / ‖D q p‖) = ∫ p in (0 : ℝ)..P, K * (p / ‖D q p‖) from
      (intervalIntegral.integral_const_mul _ _).symm]
    apply intervalIntegral.norm_integral_le_of_norm_le hP _ hiK
    filter_upwards with p hp
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.1]
    change p * ‖H u p‖ * ‖D q p‖⁻¹ ≤ K * (p / ‖D q p‖)
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm K p]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK u hu p ⟨hp.1.le, hp.2⟩) hp.1.le) (inv_nonneg.mpr (norm_nonneg _))
  have _ht : ∀ᶠ q in l, IntervalIntegrable (fun p : ℝ => (p : ℂ) * (D q p)⁻¹) volume 0 P :=
    hd.mono fun q hq =>
      (Complex.continuous_ofReal.mul ((hDc q).inv₀ hq)).intervalIntegrable _ _
  have _hn : ∀ᶠ q in l, IntervalIntegrable (fun p : ℝ => p / ‖D q p‖) volume 0 P :=
    hd.mono fun q hq =>
      (continuous_id.div (hDc q).norm (fun p => norm_ne_zero_iff.mpr (hq p))).intervalIntegrable _ _
  have ht : Tendsto (fun q => ∫ p in (0 : ℝ)..P, (p : ℂ) * (D q p)⁻¹) l (nhds I) :=
    tendsto_integral_radial_constant_interior v P a z hv ha hcut hz upper hs
  have he : Tendsto (fun q => L * ‖(∫ p in (0 : ℝ)..P, (p : ℂ) * (D q p)⁻¹) - I‖ + (C * K) * (√(w q) * (∫ p in (0 : ℝ)..P, p / ‖D q p‖))) l (nhds 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_add] using
      (((ht.sub_const I).norm.const_mul L).add (hsmall.const_mul (C * K)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine (he.eventually (Iio_mem_nhds hε)).mp ?_
  have hpos : ∀ᶠ q in l, 0 < w q := hw.eventually self_mem_nhdsWithin
  refine hfull.mp (hC.mp (hd.mp (hpos.mono ?_)))
  intro q hwq hq hc hqfull
  have _hwq : 0 ≤ w q := hwq.le
  have _hni : IntervalIntegrable (fun p : ℝ => p / ‖D q p‖) volume 0 P :=
    (continuous_id.div (hDc q).norm (fun p => norm_ne_zero_iff.mpr (hq p))).intervalIntegrable _ _
  have _hti : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (D q p)⁻¹) volume 0 P :=
    (Complex.continuous_ofReal.mul ((hDc q).inv₀ hq)).intervalIntegrable _ _
  intro hεq u hu
  have _hfi := hqfull u hu
  have _hbi : IntervalIntegrable (fun p : ℝ => (p : ℂ) * H u p) volume 0 P :=
    (Complex.continuous_ofReal.mul (hH u hu)).intervalIntegrable _ _
  let T := ∫ p in (0 : ℝ)..P, (p : ℂ) * (D q p)⁻¹
  rw [dist_comm, dist_eq_norm]
  have hx := integral_radial_subtracted_eq v P a (z q) (f₀ u) (H u) (hH u hu) hq
  change f₀ u * T - (∫ p in (0 : ℝ)..P, (p : ℂ) * H u p) + (z q - a) * B q u hu hq = _ at hx
  rw [← hx, show f₀ u * T - (∫ p in (0 : ℝ)..P, (p : ℂ) * H u p) + (z q - a) * B q u hu hq -
      (f₀ u * I - ∫ p in (0 : ℝ)..P, (p : ℂ) * H u p) =
        f₀ u * (T - I) + (z q - a) * B q u hu hq by ring]
  apply lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ hεq)
  rw [norm_mul, norm_mul, show (C * K) * (√(w q) * (∫ p in (0 : ℝ)..P, p / ‖D q p‖)) =
    (C * √(w q)) * (K * (∫ p in (0 : ℝ)..P, p / ‖D q p‖)) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (hL u hu) (norm_nonneg _))
    (mul_le_mul hc (hB q u hu hq) (norm_nonneg _) ((norm_nonneg _).trans hc))

/-- A regular numerator at the clean pole gives an ordinary subtracted integral plus
the explicit boundary of the constant channel. Here `f₀` is its shell value and
`H` its continuous divided difference in squared momentum. It suffices that the
center drift be bounded by a multiple of the square root of the vanishing weight
and that the weighted pair mass be bounded; no convergence of the unweighted
single *absolute* resolvent is assumed. -/
theorem tendsto_integral_radial_subtracted {ι : Type*} {l : Filter ι}
    (v P a : ℝ) (z : ι → ℂ) (w : ι → ℝ) (hv : v ≠ 0) (hP : 0 ≤ P)
    (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2) (hz : Tendsto z l (nhds (a : ℂ)))
    (upper : Bool) (hs : ∀ᶠ q in l, if upper then 0 < (z q).im else (z q).im < 0)
    (hw : Tendsto w l (nhdsWithin 0 (Set.Ioi 0)))
    (C : ℝ) (hC : ∀ᶠ q in l, ‖z q - a‖ ≤ C * √(w q))
    (hM : l.IsBoundedUnder (· ≤ ·) fun q => w q *
      (∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))))
    (f₀ : ℂ) (H : ℝ → ℂ) (hH : Continuous H) :
    Tendsto (fun q => ∫ p in (0 : ℝ)..P, (p : ℂ) *
      (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) l
      (nhds (f₀ * (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
        Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a)
          (if upper then Real.pi else -Real.pi)) - ∫ p in (0 : ℝ)..P, (p : ℂ) * H p)) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := P)).bddAbove_image hH.norm.continuousOn
  have _hfull : ∀ᶠ q in l, IntervalIntegrable (fun p : ℝ => (p : ℂ) *
        (f₀ + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
        volume 0 P :=
    (eventually_nonreal hs).mono fun q hq => intervalIntegrable_subtracted v P a (z q) f₀ H hH hq
  have hu := tendstoUniformlyOn_integral_radial_subtracted (Set.univ : Set Unit) v P a z w
    hv hP ha hcut hz upper hs hw C hC hM (fun _ => f₀) (fun _ => H) (fun _ _ => hH)
    ‖f₀‖ K (fun _ _ => le_rfl) (fun _ _ p hp => hK (Set.mem_image_of_mem _ hp))
  dsimp only at hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine (Metric.tendstoUniformlyOn_iff.mp hu ε hε).mp ((eventually_nonreal hs).mono ?_)
  intro q hzq
  have _hi := intervalIntegrable_subtracted v P a (z q) f₀ H hH hzq
  have _hd (p : ℝ) := sub_ofReal_ne_zero _ hzq (v ^ 2 * p ^ 2)
  intro hq
  rw [dist_comm]
  exact hq () (Set.mem_univ ())

end
end RadialResolvent
