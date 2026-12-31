import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.FiniteHankel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# The real boundary of the unit-frequency radial resolvent

For a cutoff above one, subtracting the shell value gives the Cauchy principal
value with the explicit logarithm of the ratio of endpoint distances in squared
momentum. At coincident frequencies the divided difference is filled continuously.
-/

namespace BesselRadialMoments

noncomputable section
open MeasureTheory Filter BesselHypergeometric
open scoped ComplexConjugate Topology

/-- Regular remainder after subtracting a pole at unit radial frequency. -/
def shellRemainder (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 1 + (x : ℂ) = 0 then 0 else -((x : ℂ) / (1 + x)) * dslope f 1 x

private theorem radial_add_ne {x : ℝ} (hx : 0 ≤ x) : 1 + (x : ℂ) ≠ 0 := by
  exact_mod_cast (show 1 + x ≠ 0 by positivity)

theorem radial_gap_ne {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ 1) : 1 - (x : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (show 1 - x^2 ≠ 0 by intro he; apply hne; nlinarith)

/-- Principal value of the radial integral with weight `x/(1−x²)` at cutoff `L > 1`. -/
def radialPV (L : ℝ) (f : ℝ → ℂ) (hL : 1 < L)
    (_hi : IntervalIntegrable (shellRemainder f) volume 0 L) : ℂ :=
  have _hlog : 0 < L ^ 2 - 1 := by nlinarith
  (∫ x in (0 : ℝ)..L, shellRemainder f x) - (Real.log (L ^ 2 - 1) : ℂ) / 2 * f 1

theorem shellRemainder_eq (f : ℝ → ℂ) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ 1) :
    have _hg := radial_gap_ne hx hne
    shellRemainder f x = (x : ℂ) * (f x - f 1) / (1 - (x : ℂ) ^ 2) := by
  intro _hg
  have h₂ := radial_add_ne hx
  rw [shellRemainder, ite_eq_right h₂, dslope_of_ne f hne, slope_def_module, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  have h₁ : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [show 1 - (x : ℂ) ^ 2 = -((x : ℂ) - 1) * (1 + x) by ring]
  field_simp

theorem continuousOn_shellRemainder {f : ℝ → ℂ} (hc : Continuous f)
    (hd : DifferentiableAt ℝ f 1) :
    ContinuousOn (shellRemainder f) (Set.Ici 0) := by
  have h : Continuous (dslope f 1) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hc.continuousOn, hd⟩)
  have hc₀ := Complex.continuous_ofReal.continuousOn.div
    ((continuous_const (y := (1 : ℂ))).add Complex.continuous_ofReal).continuousOn
    (s := Set.Ici 0) (fun x hx => radial_add_ne (Set.mem_Ici.mp hx))
  exact (hc₀.neg.mul h.continuousOn).congr (fun x hx => ite_eq_right (radial_add_ne hx))

theorem intervalIntegrable_shellRemainder {f : ℝ → ℂ} (hc : Continuous f)
    (hd : DifferentiableAt ℝ f 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (shellRemainder f) volume a b :=
  ((continuousOn_shellRemainder hc hd).mono (fun _ (hx : _ ∈ Set.uIcc a b) =>
    (le_min ha hb).trans hx.1)).intervalIntegrable

/-- The divided difference of the scaled zeroth Bessel profile is integrable
on the physical radial interval. -/
theorem intervalIntegrable_shellJ₀ (s : ℝ) {L : ℝ} (hL : 1 < L) :
    IntervalIntegrable (shellRemainder (fun x => Complex.besselJ 0 (↑(x * s) : ℂ))) volume 0 L := by
  have hd : Differentiable ℝ (fun x => Complex.besselJ 0 (↑(x * s) : ℂ)) := fun x => by
    simpa only [mul_comm s] using (hasDerivAt_scaled_besselJ_zero s x).differentiableAt
  exact intervalIntegrable_shellRemainder hd.continuous (hd 1) le_rfl (zero_le_one.trans hL.le)

/-- The same regularity holds for the first radial moment. -/
theorem intervalIntegrable_shellJ₁ (s : ℝ) {L : ℝ} (hL : 1 < L) :
    IntervalIntegrable (shellRemainder (fun x : ℝ => (x : ℂ) * Complex.besselJ 1 (↑(x * s) : ℂ))) volume 0 L := by
  have hd : Differentiable ℝ (fun x : ℝ => (x : ℂ) * Complex.besselJ 1 (↑(x * s) : ℂ)) := fun x => by
    simpa only [mul_comm s] using (hasDerivAt_mul_scaled_besselJ_one s x).differentiableAt
  exact intervalIntegrable_shellRemainder hd.continuous (hd 1) le_rfl (zero_le_one.trans hL.le)

theorem radialPV_linear (L : ℝ) (hL : 1 < L) {f g : ℝ → ℂ}
    (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    (hg : Continuous g) (hg' : DifferentiableAt ℝ g 1) (a b : ℂ) :
    radialPV L (fun x => a * f x + b * g x) hL
      (intervalIntegrable_shellRemainder ((hf.const_mul a).add (hg.const_mul b))
        ((hf'.const_mul a).add (hg'.const_mul b)) le_rfl (zero_le_one.trans hL.le)) =
      a * radialPV L f hL (intervalIntegrable_shellRemainder hf hf' le_rfl (zero_le_one.trans hL.le)) +
      b * radialPV L g hL (intervalIntegrable_shellRemainder hg hg' le_rfl (zero_le_one.trans hL.le)) := by
  have hn := zero_le_one.trans hL.le
  have _hi := intervalIntegrable_shellRemainder ((hf.const_mul a).add (hg.const_mul b))
    ((hf'.const_mul a).add (hg'.const_mul b)) (le_refl 0) hn
  have he : (∫ x in (0 : ℝ)..L, shellRemainder (fun t => a * f t + b * g t) x) =
      ∫ x in (0 : ℝ)..L, a * shellRemainder f x + b * shellRemainder g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
    rw [Set.uIoc_of_le hn]
    intro h
    have _hg := radial_gap_ne h.1.le hx
    simp only [shellRemainder_eq _ h.1.le hx]
    field_simp
    ring
  unfold radialPV
  rw [he, intervalIntegral.integral_add
    ((intervalIntegrable_shellRemainder hf hf' le_rfl hn).const_mul a)
    ((intervalIntegrable_shellRemainder hg hg' le_rfl hn).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem conj_radialPV {L : ℝ} (hL : 1 < L) {f : ℝ → ℂ}
    (hi : IntervalIntegrable (shellRemainder f) volume 0 L) (hf : ∀ x, conj (f x) = f x) :
    conj (radialPV L f hL hi) = radialPV L f hL hi := by
  have _hi : Integrable (shellRemainder f) (volume.restrict (Set.Ioc 0 L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one.trans hL.le)).mp hi
  have _hc : Integrable (fun x => conj (shellRemainder f x)) (volume.restrict (Set.Ioc 0 L)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp _hi
  unfold radialPV
  rw [map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, hf,
    intervalIntegral.integral_of_le (zero_le_one.trans hL.le), ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1),
    ae_restrict_mem measurableSet_Ioc] with x hx h
  have _hg := radial_gap_ne h.1.le hx
  simp only [shellRemainder_eq _ h.1.le hx, map_div₀, map_mul, map_sub, map_one, map_pow,
    Complex.conj_ofReal, hf]

/-- The continuous divided difference in a parameter can be integrated on any
compact rectangle. The formula uses a unit interval even for negative increments. -/
private theorem continuous_dslope_param {F D : ℝ → ℝ → ℂ}
    (hd : ∀ s x, HasDerivAt (F s) (D s x) x) (hc : Continuous (Function.uncurry D)) :
    Continuous (fun z : ℝ × ℝ => dslope (F z.1) 1 z.2) := by
  let H (z : ℝ × ℝ) (t : ℝ) := D z.1 (1 + t * (z.2 - 1))
  have hH : Continuous (Function.uncurry H) :=
    hc.comp (continuous_fst.fst.prodMk (continuous_const.add
      (continuous_snd.mul (continuous_fst.snd.sub continuous_const))))
  have _hi (z : ℝ × ℝ) : IntervalIntegrable (H z) volume 0 1 :=
    (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have he (z : ℝ × ℝ) : dslope (F z.1) 1 z.2 = ∫ t in (0 : ℝ)..1, H z t := by
    rcases z with ⟨s, x⟩
    by_cases h : x = 1
    · subst x
      have _hd := (hd s 1).differentiableAt
      simp [H, dslope_same, (hd s 1).deriv]
    have hi : Continuous (H (s, x)) := hH.comp (continuous_const.prodMk continuous_id)
    have ht (t : ℝ) : HasDerivAt (fun y => F s (1 + y * (x - 1)))
        ((x - 1) • H (s, x) t) t := by
      have ha : HasDerivAt (fun y => 1 + y * (x - 1)) (x - 1) t := by
        simpa using ((hasDerivAt_id' t).mul_const (x - 1)).const_add 1
      exact (hd s _).scomp t ha
    have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f' := fun t => (x - 1) • H (s, x) t) (fun t _ => ht t)
      ((hi.const_smul (x - 1)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul] at he'
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at he'
    apply smul_right_injective ℂ (sub_ne_zero.mpr h)
    dsimp only
    rw [sub_smul_dslope, he']
  simp_rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH _ _

/-- Interchanging the radial principal value with a finite integral is justified
by joint continuity of the divided difference. Both resulting integrals exist. -/
theorem integral_radialPV_comm (L R : ℝ) {S : ℝ} (hL : 1 < L) (hR : S ≤ R)
    (F D : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry F))
    (hd : ∀ s x, HasDerivAt (F s) (D s x) x) (hdc : Continuous (Function.uncurry D)) :
    let h := fun s => intervalIntegrable_shellRemainder
      (continuous_iff_continuousAt.mpr fun x => (hd s x).continuousAt)
      (hd s 1).differentiableAt le_rfl (zero_le_one.trans hL.le)
    IntervalIntegrable (fun s => radialPV L (F s) hL (h s)) volume S R ∧
      ∃ hi : IntervalIntegrable (shellRemainder (fun x => ∫ s in S..R, F s x)) volume 0 L,
        (∫ s in S..R, radialPV L (F s) hL (h s)) =
          radialPV L (fun x => ∫ s in S..R, F s x) hL hi := by
  intro h
  have hn := zero_le_one.trans hL.le
  let U (s x : ℝ) := shellRemainder (F s) x
  have hu : ContinuousOn (Function.uncurry U) (Set.Icc S R ×ˢ Set.Icc 0 L) := by
    have hc' : Continuous (fun z : ℝ × ℝ => (z.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
    have hw := hc'.continuousOn.div ((continuous_const (y := (1 : ℂ))).add hc').continuousOn
      (s := Set.Icc S R ×ˢ Set.Icc 0 L) (fun z hz => radial_add_ne hz.2.1)
    exact (hw.neg.mul (continuous_dslope_param hd hdc).continuousOn).congr
      (fun z hz => ite_eq_right (radial_add_ne hz.2.1))
  have hi : Integrable (Function.uncurry U)
      ((volume.restrict (Set.Ioc S R)).prod (volume.restrict (Set.Ioc 0 L))) := by
    rw [Measure.prod_restrict]
    exact (hu.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF (x : ℝ) : Continuous fun s => F s x := hc.comp (continuous_id.prodMk continuous_const)
  have _hiF (x : ℝ) := (hF x).intervalIntegrable (μ := volume) S R
  have hsetF (x : ℝ) : Integrable (fun s => F s x) (volume.restrict (Set.Ioc S R)) :=
    (_hiF x).1
  have _hU (s : ℝ) : Integrable (shellRemainder (F s)) (volume.restrict (Set.Ioc 0 L)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mp (h s)
  have _hV (x : ℝ) : Integrable (fun s => shellRemainder (F s) x)
      (volume.restrict (Set.Ioc S R)) := by
    by_cases hx : 1 + (x : ℂ) = 0
    · simp [shellRemainder, hx]
    have ht : Continuous fun s => dslope (F s) 1 x :=
      (continuous_dslope_param hd hdc).comp (continuous_id.prodMk continuous_const)
    simp only [shellRemainder, ite_eq_right hx]
    exact (ht.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hleft : Integrable (fun s => ∫ x in Set.Ioc 0 L, shellRemainder (F s) x)
      (volume.restrict (Set.Ioc S R)) := hi.integral_prod_left
  have hright : Integrable (fun x => ∫ s in Set.Ioc S R, shellRemainder (F s) x)
      (volume.restrict (Set.Ioc 0 L)) := hi.integral_prod_right
  have he : (fun x => ∫ s in Set.Ioc S R, shellRemainder (F s) x) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      shellRemainder (fun x => ∫ s in S..R, F s x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with x hx hn'
    have _hg := radial_gap_ne hx.1.le hn'
    have hdiff : Integrable (fun s => F s x - F s 1) (volume.restrict (Set.Ioc S R)) :=
      (hsetF x).sub (hsetF 1)
    have hnum := hdiff.const_mul (x : ℂ)
    have _hquot := hnum.div_const (1 - (x : ℂ)^2)
    simp only [shellRemainder_eq _ hx.1.le hn', intervalIntegral.integral_of_le hR]
    rw [integral_div, integral_const_mul, integral_sub (hsetF x) (hsetF 1)]
  have _hlog : 0 < L ^ 2 - 1 := by nlinarith
  have hconst := (hsetF 1).const_mul ((Real.log (L ^ 2 - 1) : ℂ) / 2)
  have hsub : Integrable (fun s =>
      (∫ x in Set.Ioc 0 L, shellRemainder (F s) x) - (Real.log (L ^ 2 - 1) : ℂ) / 2 * F s 1)
      (volume.restrict (Set.Ioc S R)) := hleft.sub hconst
  have houter : IntervalIntegrable (fun s => radialPV L (F s) hL (h s)) volume S R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    simp only [radialPV, intervalIntegral.integral_of_le hn]
    exact hsub
  have hrow := hright.congr he
  have hirow : IntervalIntegrable
      (shellRemainder (fun x => ∫ s in S..R, F s x)) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mpr hrow
  refine ⟨houter, hirow, ?_⟩
  simp only [intervalIntegral.integral_of_le hR] at he
  have hsetRow := hright.congr he
  have _hsetPV : IntervalIntegrable
      (shellRemainder (fun x => ∫ s in Set.Ioc S R, F s x)) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mpr hsetRow
  have _houter : IntervalIntegrable (fun s =>
      (∫ x in (0 : ℝ)..L, shellRemainder (F s) x) - (Real.log (L ^ 2 - 1) : ℂ) / 2 * F s 1)
      volume S R := houter
  have _houterSet : IntervalIntegrable (fun s =>
      (∫ x in Set.Ioc 0 L, shellRemainder (F s) x) - (Real.log (L ^ 2 - 1) : ℂ) / 2 * F s 1)
      volume S R := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hsub
  unfold radialPV
  simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hn]
  rw [integral_sub hleft hconst, integral_const_mul]
  have hswap : (∫ s in Set.Ioc S R, ∫ x in Set.Ioc 0 L, shellRemainder (F s) x) =
      ∫ x in Set.Ioc 0 L, ∫ s in Set.Ioc S R, shellRemainder (F s) x := integral_integral_swap hi
  rw [hswap, integral_congr_ae he]

end
end BesselRadialMoments
