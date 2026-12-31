import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.PrincipalValue

set_option linter.style.header false

/-!
# A mixed radial moment of orders zero, one and two

Pairing the two Bessel systems before taking principal values leaves a boundary
term and a finite Hankel integral with a weight vanishing at the origin.
-/

namespace BesselRadialMoments

noncomputable section
open MeasureTheory Filter BesselHypergeometric
open scoped Topology

local notation "J₀" => (fun x : ℝ => Complex.besselJ 0 x)
local notation "J₁" => (fun x : ℝ => Complex.besselJ 1 x)
local notation "J₂" => (fun x : ℝ => Complex.besselJ 2 x)

private theorem continuous_besselJ_two_real : Continuous J₂ := by
  simpa using (show Continuous (fun x : ℝ => Complex.besselJ ((2 : ℕ) : ℂ) x) from
    continuous_iff_continuousAt.mpr fun x => (besselJ_nat_hasDerivAt 2 x).comp_ofReal.continuousAt)

/-- Mixed Bessel moment with a variable last frequency. -/
def mixedBesselKernel (s x : ℝ) : ℂ :=
  J₁ s * (J₁ s ^ 2 + J₀ s * (J₀ s - J₂ s)) * J₀ (x * s) +
    J₀ s * J₁ s ^ 2 * ((x : ℂ) * J₁ (x * s))

/-- Bilinear expression whose derivative drops the denominator of the resolvent. -/
def besselPair (s x : ℝ) : ℂ :=
  ((s : ℂ) * J₀ s - J₁ s) * J₀ (x * s) + J₁ s * x * (s * J₁ (x * s))

theorem continuous_besselPair : Continuous (Function.uncurry besselPair) := by
  have h : Continuous fun z : ℝ × ℝ => z.2 * z.1 := continuous_snd.mul continuous_fst
  have u := continuous_besselJ_zero_real
  have v := continuous_besselJ_one_real
  have w := Complex.continuous_ofReal
  exact ((((w.mul u).sub v).comp continuous_fst).mul (u.comp h)).add
    (((v.comp continuous_fst).mul (w.comp continuous_snd)).mul ((w.comp continuous_fst).mul (v.comp h)))

private theorem continuous_besselPair_left (x : ℝ) :
    Continuous fun t => besselPair t x := by
  simpa only [Function.comp_def, Function.uncurry] using
    continuous_besselPair.comp (show Continuous (fun t : ℝ => (t, x)) from
      continuous_id.prodMk continuous_const)

private theorem continuous_mixed : Continuous (Function.uncurry mixedBesselKernel) := by
  have h : Continuous fun z : ℝ × ℝ => z.2 * z.1 := continuous_snd.mul continuous_fst
  have u := continuous_besselJ_zero_real
  have v := continuous_besselJ_one_real
  exact (((v.mul ((v.pow 2).add (u.mul (u.sub continuous_besselJ_two_real)))).comp
    continuous_fst).mul (u.comp h)).add (((u.mul (v.pow 2)).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp continuous_snd).mul (v.comp h)))

private theorem intervalIntegrable_mixedBesselKernel (x a b : ℝ) :
    IntervalIntegrable (fun s => mixedBesselKernel s x) volume a b :=
  (continuous_mixed.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

private theorem intervalIntegrable_mixedRemainder (x R : ℝ) :
    IntervalIntegrable (fun s => besselPair s 1 * J₁ s * s * J₀ (x * s)) volume 0 R :=
  ((((continuous_besselPair_left 1).mul continuous_besselJ_one_real).mul Complex.continuous_ofReal).mul
    (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem hasDerivAt_besselJ_one_real {s : ℝ} (hs : 0 < s) :
    HasDerivAt J₁ (J₀ s - J₁ s / (s : ℂ)) s := by
  have he : 2 * J₁ s = (s : ℂ) * (J₀ s + J₂ s) := by
    simpa using besselJ_nat_recurrence 0 (s : ℂ)
  apply (besselJ_one_hasDerivAt s).comp_ofReal.congr_deriv
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  linear_combination he

private theorem deriv_pair (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => besselPair t x)
      ((J₁ s / (s : ℂ) - (1 - (x : ℂ)^2) * s * J₁ s) * J₀ (x * s)) s := by
  have hd := hasDerivAt_besselJ_one_real hs
  apply (((((hasDerivAt_id' s).ofReal_comp.mul
    (besselJ_zero_hasDerivAt s).comp_ofReal).sub hd).mul
    (hasDerivAt_scaled_besselJ_zero x s)).add ((hd.mul_const (x : ℂ)).mul
    (hasDerivAt_mul_scaled_besselJ_one x s))).congr_deriv
  simp only [Pi.mul_apply, Pi.sub_apply, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  ring

private theorem deriv_pair_product (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => besselPair t 1 * besselPair t x)
      (mixedBesselKernel s x - (1 - (x : ℂ)^2) *
        (besselPair s 1 * J₁ s * s * J₀ (x * s))) s := by
  have he : 2 * J₁ s = (s : ℂ) * (J₀ s + J₂ s) := by
    simpa using besselJ_nat_recurrence 0 (s : ℂ)
  apply ((deriv_pair 1 hs).mul (deriv_pair x hs)).congr_deriv
  simp only [besselPair, mixedBesselKernel, Complex.ofReal_one, one_mul]
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  linear_combination -J₀ s * J₁ s * J₀ (x * s) * he

private theorem integral_mixed (x R : ℝ) (hR : 0 ≤ R) :
    (∫ s in (0 : ℝ)..R, mixedBesselKernel s x) =
      besselPair R 1 * besselPair R x + (1 - (x : ℂ)^2) *
        (∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * s * J₀ (x * s)) := by
  have ha := continuous_besselPair_left
  have hb : Continuous fun s => mixedBesselKernel s x := by
    simpa only [Function.comp_def, Function.uncurry] using
      continuous_mixed.comp (show Continuous (fun t : ℝ => (t, x)) from
        continuous_id.prodMk continuous_const)
  have hc : Continuous fun s => besselPair s 1 * J₁ s * s * J₀ (x * s) :=
    (((ha 1).mul continuous_besselJ_one_real).mul Complex.continuous_ofReal).mul
      (continuous_besselJ_zero_real.comp (continuous_const.mul continuous_id))
  have _hic := (hc.const_mul (1 - (x : ℂ)^2)).intervalIntegrable (μ := volume) 0 R
  have hi := (hb.sub (hc.const_mul (1 - (x : ℂ)^2))).intervalIntegrable (μ := volume) 0 R
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (f := fun t => besselPair t 1 * besselPair t x)
    (f' := fun t => mixedBesselKernel t x - (1 - (x : ℂ)^2) *
      (besselPair t 1 * J₁ t * t * J₀ (x * t)))
    ((ha 1).mul (ha x)).continuousOn
    (fun s hs => deriv_pair_product x hs.1)
    hi
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
    ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at he
  have hz : besselPair 0 1 = 0 := by simp [besselPair, Complex.besselJ_zero]
  rw [hz, zero_mul, sub_zero, sub_eq_iff_eq_add] at he
  exact he

theorem hasDerivAt_besselPair (s x : ℝ) :
    HasDerivAt (besselPair s)
      (((s : ℂ) * J₀ s - J₁ s) * (-(s : ℂ) * J₁ (s * x)) +
        J₁ s * s * ((s : ℂ) * x * J₀ (s * x))) x := by
  have he : besselPair s = fun t => ((s : ℂ) * J₀ s - J₁ s) * J₀ (s * t) +
      J₁ s * s * (t * J₁ (s * t)) := by
    ext1 t
    rw [besselPair, mul_comm t s]
    ring
  rw [he]
  exact ((hasDerivAt_scaled_besselJ_zero s x).const_mul _).add
    ((hasDerivAt_mul_scaled_besselJ_one s x).const_mul _)

theorem continuous_besselPair_right (s : ℝ) : Continuous (besselPair s) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselPair s x).continuousAt

theorem intervalIntegrable_shellMixed (s : ℝ) {L : ℝ} (hL : 1 < L) :
    IntervalIntegrable (shellRemainder (mixedBesselKernel s)) volume 0 L := by
  let a := J₁ s * (J₁ s ^ 2 + J₀ s * (J₀ s - J₂ s))
  let b := J₀ s * J₁ s ^ 2
  have he : mixedBesselKernel s = fun t => a * J₀ (s * t) + b * (t * J₁ (s * t)) := by
    ext1 t
    rw [mixedBesselKernel, mul_comm t s]
  rw [he]
  have hd (x : ℝ) := ((hasDerivAt_scaled_besselJ_zero s x).const_mul a).add
    ((hasDerivAt_mul_scaled_besselJ_one s x).const_mul b)
  exact intervalIntegrable_shellRemainder (continuous_iff_continuousAt.mpr fun x =>
    (hd x).continuousAt) (hd 1).differentiableAt le_rfl (zero_le_one.trans hL.le)

theorem intervalIntegrable_shellPair (s : ℝ) {L : ℝ} (hL : 1 < L) :
    IntervalIntegrable (shellRemainder (besselPair s)) volume 0 L :=
  intervalIntegrable_shellRemainder (continuous_besselPair_right s)
    (hasDerivAt_besselPair s 1).differentiableAt le_rfl (zero_le_one.trans hL.le)

private theorem mixed_comm (L S R : ℝ) (hL : 1 < L) (hR : S ≤ R) :
    IntervalIntegrable (fun s => radialPV L (mixedBesselKernel s) hL
      (intervalIntegrable_shellMixed s hL)) volume S R ∧
    ∃ hi : IntervalIntegrable (shellRemainder (fun x => ∫ s in S..R,
        mixedBesselKernel s x)) volume 0 L,
      (∫ s in S..R, radialPV L (mixedBesselKernel s) hL (intervalIntegrable_shellMixed s hL)) =
        radialPV L (fun x => ∫ s in S..R, mixedBesselKernel s x) hL hi := by
  have _hi (x : ℝ) := intervalIntegrable_mixedBesselKernel x S R
  let a (s : ℝ) := J₁ s * (J₁ s ^ 2 + J₀ s * (J₀ s - J₂ s))
  let b (s : ℝ) := J₀ s * J₁ s ^ 2
  let D (s x : ℝ) := a s * (-(s : ℂ) * J₁ (s * x)) + b s * ((s : ℂ) * x * J₀ (s * x))
  apply integral_radialPV_comm L R hL hR _ D continuous_mixed
  · intro s x
    have he : mixedBesselKernel s = fun t => a s * J₀ (s * t) + b s * (t * J₁ (s * t)) := by
      ext1 t
      rw [mixedBesselKernel, mul_comm t s]
    rw [he]
    exact ((hasDerivAt_scaled_besselJ_zero s x).const_mul _).add
      ((hasDerivAt_mul_scaled_besselJ_one s x).const_mul _)
  · have u := continuous_besselJ_zero_real
    have v := continuous_besselJ_one_real
    have ha : Continuous a := v.mul ((v.pow 2).add (u.mul (u.sub continuous_besselJ_two_real)))
    have hb : Continuous b := u.mul (v.pow 2)
    have h : Continuous fun z : ℝ × ℝ => z.1 * z.2 := continuous_fst.mul continuous_snd
    have w := Complex.continuous_ofReal
    exact ((ha.comp continuous_fst).mul ((w.neg.comp continuous_fst).mul (v.comp h))).add
      ((hb.comp continuous_fst).mul (((w.comp continuous_fst).mul
        (w.comp continuous_snd)).mul (u.comp h)))

theorem intervalIntegrable_radialPV_mixed (L R : ℝ) (hL : 1 < L) :
    IntervalIntegrable (fun s => radialPV L (mixedBesselKernel s) hL
      (intervalIntegrable_shellMixed s hL)) volume 0 R :=
  have _hi := intervalIntegrable_mixedBesselKernel
  match le_total 0 R with
  | Or.inl hR => (mixed_comm L 0 R hL hR).1
  | Or.inr hR => (mixed_comm L R 0 hL hR).1.symm

theorem intervalIntegrable_besselPair_remainder (L R : ℝ) :
    IntervalIntegrable (fun s => besselPair s 1 * J₁ s * (L * J₁ (L * s))) volume 0 R :=
  (((continuous_besselPair_left 1).mul continuous_besselJ_one_real).mul
    (continuous_const.mul (continuous_besselJ_one_real.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _

private theorem residual_integral (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..L, (x : ℂ) *
      (∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * s * J₀ (x * s))) =
    ∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * (L * J₁ (L * s)) := by
  have _hinner (x : ℝ) := intervalIntegrable_mixedRemainder x R
  have _hrem := intervalIntegrable_besselPair_remainder L R
  have hc' : Continuous (fun z : ℝ × ℝ =>
      besselPair z.2 1 * J₁ z.2 * z.2 * J₀ (z.1 * z.2)) :=
    ((((continuous_besselPair_left 1).mul continuous_besselJ_one_real).mul
      Complex.continuous_ofReal).comp continuous_snd).mul
      (continuous_besselJ_zero_real.comp (continuous_fst.mul continuous_snd))
  have _hi : IntervalIntegrable (fun x : ℝ => (x : ℂ) *
      ∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * s * J₀ (x * s)) volume 0 L :=
    (Complex.continuous_ofReal.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x s => besselPair s 1 * J₁ s * s * J₀ (x * s)) hc' _ _)).intervalIntegrable _ _
  let f (x s : ℝ) := (x : ℂ) * (besselPair s 1 * J₁ s * s * J₀ (x * s))
  have ha := continuous_besselPair_left 1
  have hc : Continuous (Function.uncurry f) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      ((((ha.mul continuous_besselJ_one_real).mul Complex.continuous_ofReal).comp continuous_snd).mul
        (continuous_besselJ_zero_real.comp (continuous_fst.mul continuous_snd)))
  calc
    _ = ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..R, f x s := by
      simp only [f, intervalIntegral.integral_const_mul]
    _ = ∫ s in (0 : ℝ)..R, ∫ x in (0 : ℝ)..L, f x s := by
      exact integral_continuous_swap f hc hL hR
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => besselPair s 1 * J₁ s * (t * J₁ (s * t)))
          (f x s) x := by
        apply ((hasDerivAt_mul_scaled_besselJ_one s x).const_mul _).congr_deriv
        dsimp only [f]
        rw [mul_comm s x]
        ring
      change (∫ x in (0 : ℝ)..L, f x s) = _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x => f x s) (fun x _ => hd x)
        ((hc.comp (continuous_id.prodMk (continuous_const (y := s)))).intervalIntegrable _ _)]
      simp [mul_comm s L]

theorem integral_mixedBesselKernel_pv (L R : ℝ) (hL : 1 < L) (hR : 0 ≤ R) :
    (∫ s in (0 : ℝ)..R, radialPV L (mixedBesselKernel s) hL (intervalIntegrable_shellMixed s hL)) =
      besselPair R 1 * radialPV L (besselPair R) hL (intervalIntegrable_shellPair R hL) +
        ∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * (L * J₁ (L * s)) := by
  have hn := zero_le_one.trans hL.le
  have _hinner (x : ℝ) := intervalIntegrable_mixedRemainder x R
  have _hrem := intervalIntegrable_besselPair_remainder L R
  have _hm (x : ℝ) := intervalIntegrable_mixedBesselKernel x 0 R
  obtain ⟨_hi, hfi, hcomm⟩ := mixed_comm L 0 R hL hR
  let C (x : ℝ) := ∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * s * J₀ (x * s)
  have ha := continuous_besselPair_left 1
  have hc : Continuous C :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s => besselPair s 1 * J₁ s * s * J₀ (x * s))
      ((((ha.mul continuous_besselJ_one_real).mul Complex.continuous_ofReal).comp continuous_snd).mul
        (continuous_besselJ_zero_real.comp (continuous_fst.mul continuous_snd))) _ _
  have hi := intervalIntegrable_shellPair R hL
  let F (x : ℝ) := besselPair R 1 * besselPair R x + (1 - (x : ℂ)^2) * C x
  have hf : (fun x => ∫ s in (0 : ℝ)..R, mixedBesselKernel s x) = F :=
    funext fun x => integral_mixed x R hR
  have _hf : IntervalIntegrable (shellRemainder F) volume 0 L := hf ▸ hfi
  rw [hcomm, ← residual_integral L R hn hR]
  unfold radialPV
  rw [hf]
  have he : (∫ x in (0 : ℝ)..L, shellRemainder F x) =
      ∫ x in (0 : ℝ)..L, besselPair R 1 * shellRemainder (besselPair R) x + x * C x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
    rw [Set.uIoc_of_le hn]
    intro h
    have hn : 1 - (x : ℂ)^2 ≠ 0 := by
      exact_mod_cast (show 1 - x^2 ≠ 0 by
        intro he
        apply hx
        nlinarith [h.1])
    rw [shellRemainder_eq _ h.1.le hx, shellRemainder_eq _ h.1.le hx]
    simp only [F, Complex.ofReal_one]
    field_simp
    ring
  rw [he, intervalIntegral.integral_add (g := fun x => (x : ℂ) * C x) (hi.const_mul _)
    ((Complex.continuous_ofReal.mul hc).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  simp only [F, C, Complex.ofReal_one]
  ring

/-- At fixed radius the high-frequency remainder tends to zero. Integration by
parts is legitimate at zero because the complete weight is continuously differentiable. -/
theorem tendsto_integral_besselPair_remainder (R : ℝ) (hR : 0 < R) :
    Tendsto (fun L : ℝ => ∫ s in (0 : ℝ)..R, besselPair s 1 * J₁ s * (L * J₁ (L * s)))
      atTop (𝓝 0) := by
  have _hi (L : ℝ) := intervalIntegrable_besselPair_remainder L R
  let F (s : ℝ) := besselPair s 1 * J₁ s
  let d (s : ℝ) := (J₀ s - J₂ s) / 2
  let D (s : ℝ) := (J₀ s - s * J₁ s - d s) * J₀ s - (s * J₀ s - J₁ s) * J₁ s +
    d s * (s * J₁ s) + J₁ s * (s * J₀ s)
  have hd (s : ℝ) : HasDerivAt F (D s * J₁ s + besselPair s 1 * d s) s := by
    have hu : HasDerivAt J₀ (-J₁ s) s := (besselJ_zero_hasDerivAt s).comp_ofReal
    have hv : HasDerivAt J₁ (d s) s := (besselJ_one_hasDerivAt s).comp_ofReal
    have hw : HasDerivAt (fun t : ℝ => (t : ℂ) * J₁ t) (s * J₀ s) s := by
      simpa using hasDerivAt_mul_scaled_besselJ_one 1 s
    have ha : HasDerivAt (fun t => besselPair t 1) (D s) s := by
      simp only [besselPair, one_mul, Complex.ofReal_one, mul_one]
      apply (((((hasDerivAt_id' s).ofReal_comp.mul hu).sub hv).mul hu).add
        (hv.mul hw)).congr_deriv
      simp only [Pi.mul_apply, Pi.sub_apply, Complex.ofReal_one, D]
      ring
    exact ha.mul hv
  have u := continuous_besselJ_zero_real
  have v := continuous_besselJ_one_real
  have w := Complex.continuous_ofReal
  have cd : Continuous d := (u.sub continuous_besselJ_two_real).div_const _
  have cD : Continuous D := (((((u.sub (w.mul v)).sub cd).mul u).sub
    (((w.mul u).sub v).mul v)).add (cd.mul (w.mul v))).add (v.mul (w.mul u))
  let G (s : ℝ) := D s * J₁ s + besselPair s 1 * d s
  have ca := continuous_besselPair_left 1
  have cg : Continuous G := (cD.mul v).add (ca.mul cd)
  have _hG (L : ℝ) : IntervalIntegrable (fun s => G s * J₀ (L * s)) volume 0 R :=
    (cg.mul (u.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have _hGn (L : ℝ) : IntervalIntegrable (fun s => G s * -J₀ (L * s)) volume 0 R :=
    (cg.mul (u.comp (continuous_const.mul continuous_id)).neg).intervalIntegrable _ _
  have he (L : ℝ) :
      (∫ s in (0 : ℝ)..R, F s * (L * J₁ (L * s))) =
        F R * -J₀ (L * R) + ∫ s in (0 : ℝ)..R, G s * J₀ (L * s) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := F) (v := fun t => -J₀ (L * t))
      (u' := G) (v' := fun t => (L : ℂ) * J₁ (L * t))
      (fun t _ => hd t)
      (fun t _ => (hasDerivAt_scaled_besselJ_zero L t).neg.congr_deriv (by ring))
      (cg.intervalIntegrable _ _)
      ((continuous_const.mul (v.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    have hf : F 0 = 0 := by simp [F, Complex.besselJ_zero]
    have _hneg : IntervalIntegrable (fun s => -(G s * J₀ (L * s))) volume 0 R := (_hG L).neg
    rw [h]
    simp only [hf, zero_mul, add_zero, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add]
  have hi : Tendsto (fun L : ℝ => ∫ s in (0 : ℝ)..R, G s * J₀ (L * s)) atTop
      (𝓝 (∫ _ in (0 : ℝ)..R, (0 : ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖G t‖)
    · exact Eventually.of_forall fun L =>
        (cg.mul (u.comp ((continuous_const (y := L)).mul continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun L => Eventually.of_forall fun t _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_besselJ_zero_le_one _)
    · exact cg.norm.intervalIntegrable _ _
    · refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hR.le] at ht
      simpa using (tendsto_scaled_besselJ_zero ht.1).const_mul (G t)
  apply Tendsto.congr' (Eventually.of_forall fun L => (he L).symm)
  simpa only [neg_zero, mul_zero, intervalIntegral.integral_zero, add_zero] using
    (((tendsto_scaled_besselJ_zero hR).neg.const_mul (F R)).add hi)

end
end BesselRadialMoments
