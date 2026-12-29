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
def radialPV (L : ℝ) (f : ℝ → ℂ) : ℂ :=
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

theorem radialPV_linear (L : ℝ) (hL : 0 ≤ L) {f g : ℝ → ℂ}
    (hf : Continuous f) (hf' : DifferentiableAt ℝ f 1)
    (hg : Continuous g) (hg' : DifferentiableAt ℝ g 1) (a b : ℂ) :
    radialPV L (fun x => a * f x + b * g x) = a * radialPV L f + b * radialPV L g := by
  have he : (∫ x in (0 : ℝ)..L, shellRemainder (fun t => a * f t + b * g t) x) =
      ∫ x in (0 : ℝ)..L, a * shellRemainder f x + b * shellRemainder g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with x hx
    rw [Set.uIoc_of_le hL]
    intro h
    have _hg := radial_gap_ne h.1.le hx
    simp only [shellRemainder_eq _ h.1.le hx]
    ring
  unfold radialPV
  rw [he, intervalIntegral.integral_add
    ((intervalIntegrable_shellRemainder hf hf' le_rfl hL).const_mul a)
    ((intervalIntegrable_shellRemainder hg hg' le_rfl hL).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem conj_radialPV {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℂ} (hf : ∀ x, conj (f x) = f x) :
    conj (radialPV L f) = radialPV L f := by
  unfold radialPV
  rw [map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, hf,
    intervalIntegral.integral_of_le hL, ← integral_conj]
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
  have he (z : ℝ × ℝ) : dslope (F z.1) 1 z.2 = ∫ t in (0 : ℝ)..1, H z t := by
    rcases z with ⟨s, x⟩
    by_cases h : x = 1
    · subst x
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

theorem integral_radialPV_comm (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (F D : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry F))
    (hd : ∀ s x, HasDerivAt (F s) (D s x) x) (hdc : Continuous (Function.uncurry D)) :
    (∫ s in (0 : ℝ)..R, radialPV L (F s)) = radialPV L (fun x => ∫ s in (0 : ℝ)..R, F s x) := by
  let U (s x : ℝ) := shellRemainder (F s) x
  have hu : ContinuousOn (Function.uncurry U) (Set.Icc 0 R ×ˢ Set.Icc 0 L) := by
    have hc' : Continuous (fun z : ℝ × ℝ => (z.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
    have hw := hc'.continuousOn.div ((continuous_const (y := (1 : ℂ))).add hc').continuousOn
      (s := Set.Icc 0 R ×ˢ Set.Icc 0 L) (fun z hz => radial_add_ne hz.2.1)
    exact (hw.neg.mul (continuous_dslope_param hd hdc).continuousOn).congr
      (fun z hz => ite_eq_right (radial_add_ne hz.2.1))
  have hi : Integrable (Function.uncurry U)
      ((volume.restrict (Set.Ioc 0 R)).prod (volume.restrict (Set.Ioc 0 L))) := by
    rw [Measure.prod_restrict]
    exact (hu.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF (x : ℝ) : Continuous fun s => F s x := hc.comp (continuous_id.prodMk continuous_const)
  unfold radialPV
  simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hL]
  have hleft : Integrable (fun s => ∫ x in Set.Ioc 0 L, shellRemainder (F s) x)
      (volume.restrict (Set.Ioc 0 R)) := hi.integral_prod_left
  rw [integral_sub hleft (((hF 1).const_mul _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self), integral_const_mul]
  have hswap : (∫ s in Set.Ioc 0 R, ∫ x in Set.Ioc 0 L, shellRemainder (F s) x) =
      ∫ x in Set.Ioc 0 L, ∫ s in Set.Ioc 0 R, shellRemainder (F s) x := integral_integral_swap hi
  rw [hswap]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with x h hx
  have _hg := radial_gap_ne h.1.le hx
  simp only [shellRemainder_eq _ h.1.le hx]
  rw [integral_div, integral_const_mul, integral_sub
    ((hF x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((hF 1).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]

end
end BesselRadialMoments
