import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolvent
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Heat operators for lower-bounded self-adjoint partial operators

For `A ≥ m I`, use the bounded positive inverse `R = (A - (m - 1) I)⁻¹`.
The continuous function of `R` equal to `exp(-β (m - 1 + 1/r))` for `r > 0`
and zero at `r = 0` gives the heat operator for `β > 0`. The value at zero
accounts for the possible spectral accumulation of the resolvent, not an
eigenvalue of `A`. No powers of the unbounded operator are formed.
-/

namespace LinearPMap

open Filter
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m β : ℝ}

private def heatResolventFunction (a β r : ℝ) : ℝ :=
  Real.exp (-β * a) * expNegInvGlue (r / β)

private theorem continuous_heatResolventFunction (a β : ℝ) :
    Continuous (heatResolventFunction a β) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const _))

private theorem heatResolventFunction_of_pos (a : ℝ) (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    heatResolventFunction a β r = Real.exp (-β * (a + r⁻¹)) := by
  rw [heatResolventFunction, expNegInvGlue, ite_eq_right (div_pos hr hβ).not_ge,
    ← Real.exp_add, inv_div, div_eq_mul_inv]
  congr 1
  ring

private theorem heatResolventFunction_of_nonpos (a : ℝ) (hβ : 0 < β)
    {r : ℝ} (hr : r ≤ 0) : heatResolventFunction a β r = 0 := by
  rw [heatResolventFunction, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hβ.le),
    mul_zero]

private theorem sub_one_lt (m : ℝ) : m - 1 < m := sub_lt_self m zero_lt_one

/-- Bounded heat operator at positive inverse temperature for a self-adjoint
partial operator with explicit form lower bound. -/
def heatOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {m β : ℝ} (hm : HasFormLowerBound A m) (_hβ : 0 < β) : H →L[ℂ] H :=
  cfc (heatResolventFunction (m - 1) β) (lowerResolvent A hA (sub_one_lt m) hm)

/-- Transport the heat multiplier from the smaller resolvent anchor to the
larger one using the first resolvent identity. See [Teschl, §2.4, Eq. (2.81)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=87). -/
private theorem heat_cfc_change_anchor
    (hA : IsSelfAdjoint A) (hβ : 0 < β) {a b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m)
    (hb : b < n) (hn : HasFormLowerBound A n) (hba : b ≤ a) :
    cfc (heatResolventFunction b β) (lowerResolvent A hA hb hn) =
      cfc (heatResolventFunction a β) (lowerResolvent A hA ha hm) := by
  let R := lowerResolvent A hA ha hm
  let S := lowerResolvent A hA hb hn
  let d : ℝ → ℝ := fun r => 1 + (a - b) * r
  let g : ℝ → ℝ := fun r => r / d r
  have hR0 := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hm)
  have hR := hR0.isSelfAdjoint
  have hd : Continuous d := continuous_const.add (continuous_const.mul continuous_id)
  have hdpos (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < d r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hba) (spectrum_nonneg_of_nonneg hR0 hr))
  have hi : ContinuousOn (fun r => (d r)⁻¹) (spectrum ℝ R) :=
    hd.continuousOn.inv₀ fun r hr => (hdpos r hr).ne'
  have hcoord : cfc d R = 1 + (a - b) • R := by
    rw [show d = (fun r : ℝ => 1 + (a - b) * r) from rfl,
      cfc_const_add (1 : ℝ) (fun r : ℝ => (a - b) * r) R (continuous_const.mul continuous_id).continuousOn hR,
      cfc_const_mul_id _ R hR, map_one]
  have hprod : cfc d R * S = R := by
    rw [hcoord]
    ext x
    let y : A.domain := ⟨S x, lowerResolvent_mem_domain hA hb hn x⟩
    have hy : A y - (b : ℂ) • (y : H) = x := apply_sub_smul_lowerResolvent hA hb hn x
    have ha' : R (A y - (a : ℂ) • (y : H)) = (y : H) := lowerResolvent_apply_shift hA ha hm y
    have hab : A y - (b : ℂ) • (y : H) =
        (A y - (a : ℂ) • (y : H)) + ((a - b : ℝ) : ℂ) • (y : H) := by
      push_cast
      module
    rw [mul_apply_eq_comp, _root_.add_apply, one_apply_eq_self,
      _root_.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
    exact (by rw [← hy, hab, R.map_add, R.map_smul, ha'] :
      R x = (y : H) + ((a - b : ℝ) : ℂ) • R (y : H)).symm
  have hinv : cfc (fun r => (d r)⁻¹) R * cfc d R = 1 := by
    rw [← cfc_mul _ _ R hi hd.continuousOn]
    exact (cfc_congr fun r hr => inv_mul_cancel₀ (hdpos r hr).ne').trans (cfc_one ℝ R)
  have hS : S = cfc g R := calc
    S = (cfc (fun r => (d r)⁻¹) R * cfc d R) * S := by rw [hinv, one_mul]
    _ = cfc (fun r => (d r)⁻¹) R * R := by rw [mul_assoc, hprod]
    _ = cfc (fun r => (d r)⁻¹) R * cfc (fun r : ℝ => r) R := by rw [cfc_id' ℝ R hR]
    _ = cfc g R := by
      rw [← cfc_mul (fun r => (d r)⁻¹) (fun r : ℝ => r) R hi continuousOn_id]
      exact cfc_congr fun r _ => by simp only [g, div_eq_mul_inv, mul_comm]
  change cfc (heatResolventFunction b β) S = cfc (heatResolventFunction a β) R
  rw [hS, ← cfc_comp (heatResolventFunction b β) g R hR (continuous_heatResolventFunction _ _).continuousOn
    (continuousOn_id.div hd.continuousOn fun r hr => (hdpos r hr).ne')]
  apply cfc_congr
  intro r hr
  obtain hz | hp := (spectrum_nonneg_of_nonneg hR0 hr).eq_or_lt
  · subst r
    change heatResolventFunction b β (g 0) = heatResolventFunction a β 0
    rw [show g 0 = 0 by simp [g], heatResolventFunction_of_nonpos _ hβ le_rfl,
      heatResolventFunction_of_nonpos _ hβ le_rfl]
  · have hpos : 0 < g r := div_pos hp (hdpos r hr)
    have he : b + (g r)⁻¹ = a + r⁻¹ := by
      dsimp only [g, d]
      rw [inv_div]
      field_simp [hp.ne']
      ring
    change heatResolventFunction b β (g r) = heatResolventFunction a β r
    rw [heatResolventFunction_of_pos _ hβ hpos, heatResolventFunction_of_pos _ hβ hp, he]

private theorem heatOperator_eq_cfc_heatResolventFunction
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {b n : ℝ} (hb : b < n) (hn : HasFormLowerBound A n) :
    heatOperator A hA hm hβ =
      cfc (heatResolventFunction b β) (lowerResolvent A hA hb hn) := by
  rcases le_total b (m - 1) with hab | hab
  · exact (heat_cfc_change_anchor hA hβ (sub_one_lt m) hm hb hn hab).symm
  · exact heat_cfc_change_anchor hA hβ hb hn (sub_one_lt m) hm hab

/-- Any real resolvent anchor strictly below a certified form lower bound
gives the same heat operator. The multiplier vanishes at zero, which may
lie in the resolvent spectrum even for an injective resolvent. -/
theorem heatOperator_eq_cfc_lowerResolvent
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {b n : ℝ} (hb : b < n) (hn : HasFormLowerBound A n) :
    heatOperator A hA hm hβ =
      cfc (fun r : ℝ => if 0 < r then Real.exp (-β * (b + r⁻¹)) else 0)
        (lowerResolvent A hA hb hn) := by
  refine (heatOperator_eq_cfc_heatResolventFunction hA hm hβ hb hn).trans
    (cfc_congr fun r _ => ?_)
  by_cases hr : 0 < r
  · rw [ite_eq_left hr, heatResolventFunction_of_pos _ hβ hr]
  · rw [ite_eq_right hr, heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hr)]

/-- The heat operator does not depend on the certified form lower bound. -/
theorem heatOperator_eq_of_formLowerBound
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {n : ℝ} (hn : HasFormLowerBound A n) :
    heatOperator A hA hm hβ = heatOperator A hA hn hβ :=
  (heatOperator_eq_cfc_lowerResolvent hA hm hβ (sub_one_lt n) hn).trans
    (heatOperator_eq_cfc_lowerResolvent hA hn hβ (sub_one_lt n) hn).symm

theorem heatOperator_isPositive
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    (heatOperator A hA hm hβ).IsPositive := by
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (cfc_nonneg fun r _ => mul_nonneg (Real.exp_nonneg _) (expNegInvGlue.nonneg (r / β)))

/-- The heat operator respects the supplied lower form bound, in operator order. -/
theorem heatOperator_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    heatOperator A hA hm hβ ≤ Real.exp (-β * m) • (1 : H →L[ℂ] H) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  have hb : ‖R‖ ≤ 1 := by
    have h := norm_lowerResolvent_le hA (sub_one_lt m) hm
    simpa only [sub_sub_cancel, inv_one] using h
  have hs (r : ℝ) (hr : r ∈ spectrum ℝ R) :
      heatResolventFunction (m - 1) β r ≤ Real.exp (-β * m) := by
    by_cases hp : 0 < r
    · have hnr := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ R hr)
      have hrl : r ≤ 1 := (Real.le_norm_self _).trans (hnr.trans hb)
      have hri : 1 ≤ r⁻¹ := by
        simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hp).mpr hrl
      rw [heatResolventFunction_of_pos _ hβ hp]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (by linarith only [hri]) (neg_nonpos.mpr hβ.le))
    · rw [heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hp)]
      exact Real.exp_nonneg _
  rw [heatOperator, ← Algebra.algebraMap_eq_smul_one]
  exact cfc_le_algebraMap _ _ R hs (continuous_heatResolventFunction _ _).continuousOn hR

private theorem norm_heatOperator_mul_lowerResolvent_sub_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    ‖heatOperator A hA hm hβ * lowerResolvent A hA (sub_one_lt m) hm -
        lowerResolvent A hA (sub_one_lt m) hm‖ ≤ ‖Real.exp (-β * (m - 1)) - 1‖ + β := by
  let a := m - 1
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let f := heatResolventFunction a β
  have hR := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  have hf : Continuous f := continuous_heatResolventFunction _ _
  have hb : ‖R‖ ≤ 1 := by
    simpa only [R, sub_sub_cancel, inv_one] using norm_lowerResolvent_le hA (sub_one_lt m) hm
  change ‖cfc f R * R - R‖ ≤ _
  have heq : cfc f R * R - R = cfc (fun r : ℝ => f r * r - r) R := calc
    _ = cfc f R * cfc (fun r : ℝ => r) R - cfc (fun r : ℝ => r) R := by
      rw [cfc_id' ℝ R hR]
    _ = _ := by
      rw [← cfc_mul f (fun r : ℝ => r) R hf.continuousOn continuousOn_id]
      exact (cfc_sub (fun r : ℝ => f r * r) (fun r : ℝ => r) R
        (hf.mul continuous_id).continuousOn continuousOn_id).symm
  rw [heq]
  refine norm_cfc_le (add_nonneg (norm_nonneg _) hβ.le) fun r hr => ?_
  have hr₀ := spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA (sub_one_lt m) hm)) hr
  obtain hz | hp := hr₀.eq_or_lt
  · simp only [← hz, mul_zero, sub_zero, norm_zero]
    exact add_nonneg (norm_nonneg _) hβ.le
  have hr₁ : r ≤ 1 := (Real.le_norm_self _).trans
    ((quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ R hr)).trans hb)
  let u := -β * r⁻¹
  have he₁ : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (inv_nonneg.mpr hp.le))
  have he₂ : ‖Real.exp u - 1‖ ≤ β * r⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr he₁)]
    have h := Real.add_one_le_exp u
    dsimp only [u] at h
    linarith only [h]
  have hs : ‖Real.exp (-β * (a + r⁻¹)) - 1‖ ≤ ‖Real.exp (-β * a) - 1‖ + β * r⁻¹ := calc
    _ = ‖(Real.exp (-β * a) - 1) * Real.exp u + (Real.exp u - 1)‖ := by
      rw [show -β * (a + r⁻¹) = -β * a + u by dsimp [u]; ring, Real.exp_add]
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he₁
        (norm_nonneg (Real.exp (-β * a) - 1))) he₂)
  calc
    ‖f r * r - r‖ = ‖Real.exp (-β * (a + r⁻¹)) - 1‖ * r := by
      rw [show f r = Real.exp (-β * (a + r⁻¹)) from heatResolventFunction_of_pos a hβ hp]
      rw [← sub_one_mul, norm_mul, Real.norm_of_nonneg hp.le]
    _ ≤ (‖Real.exp (-β * a) - 1‖ + β * r⁻¹) * r := mul_le_mul_of_nonneg_right hs hp.le
    _ ≤ _ := by
      rw [add_mul, mul_assoc β, inv_mul_cancel₀ hp.ne', mul_one]
      simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left hr₁ (norm_nonneg (Real.exp (-β * a) - 1))) (le_refl β)

/-- At positive time tending to zero, the heat operators converge on each
vector to the identity. This is strong continuity, not operator-norm continuity.
The proof uses the dense original domain and a local uniform bound, as in
[Engel–Nagel, Proposition I.5.3(c)](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf#page=54). -/
theorem tendsto_heatOperator_apply_zero
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (x : H) :
    Tendsto (fun t : ℝ => (if ht : 0 < t then heatOperator A hA hm ht else 1) x)
      (𝓝[>] 0) (𝓝 x) := by
  let K : ℝ → H →L[ℂ] H := fun t => if ht : 0 < t then heatOperator A hA hm ht else 1
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hKt (t : ℝ) (ht : 0 < t) : K t = heatOperator A hA hm ht := dite_eq_left ht
  change Tendsto (fun t => K t x) _ _
  have hd (y : A.domain) : Tendsto (fun t => K t (y : H)) (𝓝[>] 0) (𝓝 (y : H)) := by
    let u := A y - ((m - 1 : ℝ) : ℂ) • (y : H)
    have hy : R u = (y : H) := lowerResolvent_apply_shift hA (sub_one_lt m) hm y
    have hk : Continuous (fun t : ℝ => (‖Real.exp (-t * (m - 1)) - 1‖ + t) * ‖u‖) := by
      fun_prop
    have hlim : Tendsto (fun t : ℝ => (‖Real.exp (-t * (m - 1)) - 1‖ + t) * ‖u‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hk.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_mem_nhdsWithin, Metric.tendsto_nhds.mp hlim ε hε] with t ht hsmall
    have hp : 0 < t := ht
    rw [hKt t hp, ← hy, dist_eq_norm]
    change ‖(heatOperator A hA hm hp * R - R) u‖ < ε
    have hbound := (heatOperator A hA hm hp * R - R).le_opNorm u
    refine hbound.trans_lt ((mul_le_mul_of_nonneg_right
      (norm_heatOperator_mul_lowerResolvent_sub_le hA hm hp) (norm_nonneg u)).trans_lt ?_)
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hsmall)
  let M := Real.exp |m|
  have hM : 0 < M := Real.exp_pos _
  have hnear (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : ‖K t‖ ≤ M := by
    rw [hKt t ht.1]
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_nonneg _)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (heatOperator_isPositive hA hm ht.1))).mpr
      (by rw [Algebra.algebraMap_eq_smul_one]; exact heatOperator_le hA hm ht.1) |>.trans ?_
    apply Real.exp_le_exp.mpr
    calc
      -t * m = t * (-m) := by ring
      _ ≤ t * |m| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht.1.le
      _ ≤ |m| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg m)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (M + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hA.dense_domain x) δ hδ
  have hxy' : ‖x - y‖ < δ := by simpa only [dist_eq_norm] using hxy
  have herr : (M + 1) * ‖x - y‖ < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hxy'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    Metric.tendsto_nhds.mp (hd ⟨y, hy⟩) (ε / 2) (half_pos hε)] with t ht hty
  have hmap : ‖K t x - K t y‖ ≤ M * ‖x - y‖ := by
    rw [← (K t).map_sub]
    exact ((K t).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right (hnear t ht) (norm_nonneg _))
  have hstep : ‖K t y - y‖ < ε / 2 := by simpa only [dist_eq_norm] using hty
  rw [dist_eq_norm]
  calc
    ‖K t x - x‖ ≤ ‖K t x - K t y‖ + ‖K t y - y‖ + ‖y - x‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (K t y) _).trans (by
        linarith only [norm_sub_le_norm_sub_add_norm_sub (K t y) y x])
    _ < ε := by
      rw [norm_sub_rev y x]
      nlinarith only [hmap, hstep, herr]

/-- At strictly positive times the heat family is continuous in operator norm,
without an eigenbasis or a compactness assumption on the lower resolvent. -/
theorem continuousOn_heatOperator
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) :
    ContinuousOn (fun t : ℝ => if ht : 0 < t then heatOperator A hA hm ht else 1)
      (Set.Ioi 0) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR : IsSelfAdjoint R := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  let f : C(Set.Ioi (0 : ℝ) × spectrum ℝ R, ℝ) :=
    ⟨fun z => heatResolventFunction (m - 1) z.1 z.2, by
      have ht : Continuous (fun z : Set.Ioi (0 : ℝ) × spectrum ℝ R => (z.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hr : Continuous (fun z : Set.Ioi (0 : ℝ) × spectrum ℝ R => (z.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact (Real.continuous_exp.comp (ht.neg.mul continuous_const)).mul
        ((expNegInvGlue.contDiff (n := 0)).continuous.comp (hr.div ht fun z => z.1.2.ne'))⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc := (cfcHom_continuous hR).comp f.curry.continuous
  convert hc using 1
  funext t
  change (if ht : 0 < (t : ℝ) then heatOperator A hA hm ht else 1) = cfcHom hR (f.curry t)
  rw [dite_eq_left (show 0 < (t : ℝ) from t.2)]
  exact cfc_apply _ R hR (continuous_heatResolventFunction _ _).continuousOn

/-- With the identity at zero, each heat orbit is continuous on the closed
nonnegative time ray. This uses norm continuity only at strictly positive times. -/
theorem continuousOn_heatOperator_apply
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (x : H) :
    ContinuousOn (fun t : ℝ => (if ht : 0 < t then heatOperator A hA hm ht else 1) x)
      (Set.Ici 0) := by
  intro t ht
  by_cases hp : 0 < t
  · have hc := (continuousOn_heatOperator hA hm).continuousAt (Ioi_mem_nhds hp)
    exact (((ContinuousLinearMap.apply ℂ H x).continuous.continuousAt).comp hc).continuousWithinAt
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ _
    simpa only [dite_eq_right (lt_irrefl (0 : ℝ)), one_apply_eq_self] using
      tendsto_heatOperator_apply_zero hA hm x

/-- If zero belongs to the lower-resolvent spectrum, the heat operator stays
at least unit distance from the identity in operator norm at every positive time.
This spectral obstruction does not require a zero eigenvector. -/
theorem one_le_norm_heatOperator_sub_one_of_zero_mem_lowerResolvent_spectrum
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {a n : ℝ} (ha : a < n) (hn : HasFormLowerBound A n)
    (hz : (0 : ℝ) ∈ spectrum ℝ (lowerResolvent A hA ha hn)) :
    1 ≤ ‖heatOperator A hA hm hβ - 1‖ := by
  let R := lowerResolvent A hA ha hn
  let f := heatResolventFunction a β
  have hR : IsSelfAdjoint R := (lowerResolvent_isPositive hA ha hn).isSelfAdjoint
  have hf : ContinuousOn f (spectrum ℝ R) := (continuous_heatResolventFunction _ _).continuousOn
  rw [heatOperator_eq_cfc_heatResolventFunction hA hm hβ ha hn]
  change 1 ≤ ‖cfc f R - 1‖
  have hsub : cfc f R - 1 = cfc (fun r : ℝ => f r - 1) R := by
    rw [cfc_sub f (fun _ : ℝ => 1) R hf continuousOn_const, cfc_const 1 R hR, map_one]
  rw [hsub]
  have he := norm_apply_le_norm_cfc (fun r : ℝ => f r - 1) R hz
    (hf.sub continuousOn_const) hR
  simpa only [show f 0 = 0 from heatResolventFunction_of_nonpos _ hβ le_rfl,
    zero_sub, norm_neg, norm_one] using he

/-- At zero the heat family is continuous in operator norm exactly when
zero is absent from the spectrum of the lower resolvent. The condition
is valid for any anchor below a certified lower bound. Compare
[Engel–Nagel, Theorem I.3.7](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf#page=33)
for the corresponding bounded-generator distinction. -/
theorem continuousWithinAt_heatOperator_zero_iff
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    {a n : ℝ} (ha : a < n) (hn : HasFormLowerBound A n) :
    ContinuousWithinAt (fun t : ℝ => if ht : 0 < t then heatOperator A hA hm ht else 1)
      (Set.Ici 0) 0 ↔ (0 : ℝ) ∉ spectrum ℝ (lowerResolvent A hA ha hn) := by
  let K : ℝ → H →L[ℂ] H := fun t => if ht : 0 < t then heatOperator A hA hm ht else 1
  have hKt (t : ℝ) (ht : 0 < t) : K t = heatOperator A hA hm ht := dite_eq_left ht
  have hK0 : K 0 = 1 := dite_eq_right (lt_irrefl (0 : ℝ))
  rw [← continuousWithinAt_Ioi_iff_Ici]
  change ContinuousWithinAt K _ _ ↔ _
  constructor
  · intro hc hz
    have hl : Tendsto (fun t => ‖K t - 1‖) (𝓝[>] 0) (𝓝 0) := by
      have hw : ContinuousWithinAt (fun t => ‖K t - (1 : H →L[ℂ] H)‖) (Set.Ioi 0) 0 :=
        (hc.sub continuousWithinAt_const).norm
      change Tendsto _ _ (𝓝 ‖K 0 - 1‖) at hw
      simpa only [hK0, sub_self, norm_zero] using hw
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ ‖K t - 1‖ := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [hKt t ht]
      exact one_le_norm_heatOperator_sub_one_of_zero_mem_lowerResolvent_spectrum hA hm ht ha hn hz
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (ge_of_tendsto hl he)
  · intro hz
    let R := lowerResolvent A hA ha hn
    have hR0 : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hn)
    let f : C(ℝ × spectrum ℝ R, ℝ) :=
      ⟨fun z => Real.exp (-z.1 * (a + (z.2 : ℝ)⁻¹)), by
        have hr : Continuous (fun z : ℝ × spectrum ℝ R => (z.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact Real.continuous_exp.comp (continuous_fst.neg.mul (continuous_const.add
          (hr.inv₀ fun z hz' => hz (hz' ▸ z.2.2))))⟩
    have hc : Continuous (fun t => cfcHom hR0.isSelfAdjoint (f.curry t)) :=
      (cfcHom_continuous hR0.isSelfAdjoint).comp f.curry.continuous
    refine hc.continuousAt.continuousWithinAt.congr (fun t ht => ?_) ?_
    · rw [hKt t ht, heatOperator_eq_cfc_heatResolventFunction hA hm ht ha hn,
        cfc_apply _ R hR0.isSelfAdjoint (continuous_heatResolventFunction _ _).continuousOn]
      congr 1
      ext r
      exact heatResolventFunction_of_pos _ ht
        (lt_of_le_of_ne' (spectrum_nonneg_of_nonneg hR0 r.2) (fun h => hz (h ▸ r.2)))
    · have hconst : f.curry 0 = 1 := by
        apply ContinuousMap.ext
        intro r
        change Real.exp (-(0 : ℝ) * (a + (r : ℝ)⁻¹)) = 1
        simp
      rw [hK0, hconst, map_one]

/-- The bounded heat operator acts on every domain eigenvector by the
Boltzmann factor. No eigenbasis or trace-class assumption is needed. -/
theorem heatOperator_apply_of_eigenvector
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) :
    heatOperator A hA hm hβ (x : H) = (Real.exp (-β * E) : ℂ) • (x : H) := by
  by_cases hzero : (x : H) = 0
  · rw [hzero, (heatOperator A hA hm hβ).map_zero, smul_zero]
  have hE : m ≤ E := by
    have h := hm x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    change m * ‖(x : H)‖ ^ 2 ≤ ((E : ℂ) * (‖(x : H)‖ : ℂ) ^ 2).re at h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hzero))).mp h
  let a := m - 1
  have ha : a < m := sub_one_lt m
  have hEa : 0 < E - a := sub_pos.mpr (ha.trans_le hE)
  let R := lowerResolvent A hA ha hm
  have hRx : R (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • (x : H) := by
    have he := lowerResolvent_apply_shift hA ha hm x
    rw [hx, ← sub_smul, (lowerResolvent A hA ha hm).map_smul, ← Complex.ofReal_sub] at he
    calc
      R (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • ((↑(E - a) : ℂ) • R (x : H)) := by
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hEa.ne',
          Complex.ofReal_one, one_smul]
      _ = _ := congrArg (_ • ·) he
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have he := cfc_apply_eigenvector hR
    (c := (E - a)⁻¹) hRx
    (continuous_heatResolventFunction a β)
  change cfc (heatResolventFunction a β) R (x : H) = _
  rw [he, heatResolventFunction_of_pos _ hβ (inv_pos.mpr hEa), inv_inv, show a + (E - a) = E by ring]

private theorem boundedRealization_spectrum_ge
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    (B : H →L[ℂ] H) (hAB : ∀ x : A.domain, A x = B (x : H))
    {E : ℝ} (hE : E ∈ spectrum ℝ B) : m ≤ E := by
  have hB := isSelfAdjoint_of_boundedRealization A hA B hAB
  have hform (x : H) : m * ‖x‖ ^ 2 ≤ (inner ℂ x (B x)).re := by
    let S : Set H := {y | m * ‖y‖ ^ 2 ≤ (inner ℂ y (B y)).re}
    have hS : _root_.IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    have hsub : (A.domain : Set H) ⊆ S := fun y hy => by
      simpa only [S, Set.mem_ofPred_eq, hAB] using hm ⟨y, hy⟩
    exact closure_minimal hsub hS (hA.dense_domain x)
  have hlo : algebraMap ℝ (H →L[ℂ] H) m ≤ B := by
    apply ContinuousLinearMap.le_def.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨hB.sub (IsSelfAdjoint.algebraMap (H →L[ℂ] H) (show IsSelfAdjoint m from rfl)),
        fun x => ?_⟩
    change 0 ≤ (inner ℂ ((B - algebraMap ℝ (H →L[ℂ] H) m) x) x).re
    calc
      0 ≤ (inner ℂ x ((B - algebraMap ℝ (H →L[ℂ] H) m) x)).re := by
        rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
          one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact sub_nonneg.mpr (hform x)
      _ = _ := inner_re_symm (𝕜 := ℂ) _ _
  have hc : cfc (fun _ : ℝ => m) B ≤ cfc (fun t : ℝ => t) B := by
    rwa [cfc_const m B hB, cfc_id' ℝ B hB]
  exact (cfc_le_iff _ _ B continuousOn_const continuousOn_id hB).mp hc E hE

/-- In the bounded overlap the resolvent construction gives exactly the bounded
Gibbs exponential multiplier. No compactness, trace class, or eigenbasis is needed.
The multiplier is the definition of `QuantumTheory.gibbsOp`. Compare
[Teschl, §3.1, Eqs. (3.55)–(3.56)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=110)
for the restriction to the spectrum and agreement with the bounded calculus. -/
theorem heatOperator_eq_cfc_of_boundedRealization
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    (B : H →L[ℂ] H) (hAB : ∀ x : A.domain, A x = B (x : H)) :
    heatOperator A hA hm hβ = cfc (fun E : ℝ => Real.exp (-β * E)) B := by
  let a := m - 1
  let f : ℝ → ℝ := fun E => (E - a)⁻¹
  have hB := isSelfAdjoint_of_boundedRealization A hA B hAB
  have hpos (E : ℝ) (hE : E ∈ spectrum ℝ B) : 0 < E - a :=
    sub_pos.mpr ((sub_one_lt m).trans_le (boundedRealization_spectrum_ge hA hm B hAB hE))
  have hf : ContinuousOn f (spectrum ℝ B) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ fun E hE => (hpos E hE).ne'
  have hsub : cfc (fun E : ℝ => E - a) B = B - algebraMap ℝ (H →L[ℂ] H) a := by
    rw [cfc_sub (fun E : ℝ => E) (fun _ => a) B continuousOn_id continuousOn_const,
      cfc_id' ℝ B hB, cfc_const a B hB]
  have hleft : cfc f B * (B - algebraMap ℝ (H →L[ℂ] H) a) = 1 := calc
    _ = cfc (fun E => f E * (E - a)) B := by
      rw [← hsub]
      exact (cfc_mul f (fun E : ℝ => E - a) B hf
        (continuous_id.sub continuous_const).continuousOn).symm
    _ = cfc (fun _ : ℝ => (1 : ℝ)) B := cfc_congr fun E hE => inv_mul_cancel₀ (hpos E hE).ne'
    _ = 1 := by rw [cfc_const 1 B hB, map_one]
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR : R = cfc f B := by
    ext x
    have hRx : (B - algebraMap ℝ (H →L[ℂ] H) a) (R x) = x := by
      rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one,
        _root_.smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.ofReal_eq_complex_ofReal]
      simpa only [R, a, hAB] using apply_sub_smul_lowerResolvent hA (sub_one_lt m) hm x
    calc
      R x = (cfc f B * (B - algebraMap ℝ (H →L[ℂ] H) a)) (R x) := by
        rw [hleft, one_apply_eq_self]
      _ = cfc f B x := by rw [mul_apply_eq_comp, hRx]
  change cfc (heatResolventFunction a β) R = _
  rw [hR, ← cfc_comp _ _ B hB (continuous_heatResolventFunction a β).continuousOn hf]
  apply cfc_congr
  intro E hE
  change heatResolventFunction a β ((E - a)⁻¹) = _
  rw [heatResolventFunction_of_pos _ hβ (inv_pos.mpr (hpos E hE)), inv_inv,
    show a + (E - a) = E by ring]

/-- Positive times add under multiplication, without an exponential
series for an unbounded operator. -/
theorem heatOperator_add
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    heatOperator A hA hm (add_pos hβ hγ) =
      heatOperator A hA hm hβ * heatOperator A hA hm hγ := by
  unfold heatOperator
  rw [← cfc_mul _ _ _ (continuous_heatResolventFunction _ _).continuousOn
    (continuous_heatResolventFunction _ _).continuousOn]
  apply cfc_congr
  intro r _
  by_cases hp : 0 < r
  · simp only [heatResolventFunction_of_pos _ (add_pos hβ hγ) hp,
      heatResolventFunction_of_pos _ hβ hp, heatResolventFunction_of_pos _ hγ hp, ← Real.exp_add]
    congr 1
    ring
  · simp only [heatResolventFunction_of_nonpos _ (add_pos hβ hγ) (le_of_not_gt hp),
      heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hp),
      heatResolventFunction_of_nonpos _ hγ (le_of_not_gt hp), mul_zero]

/-- The heat operator is injective, even if zero is an accumulation point
of the resolvent spectrum. This does not assert bounded invertibility. -/
theorem heatOperator_injective
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    Function.Injective (heatOperator A hA hm hβ) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (lowerResolvent_isPositive hA (sub_one_lt m) hm)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz := (ContinuousLinearMap.cfc_apply_eq_zero_iff hR.isSelfAdjoint x
    (continuous_heatResolventFunction (m - 1) β).continuousOn).mp hx
  have hid := ContinuousLinearMap.cfc_apply_eq_zero_iff hR.isSelfAdjoint x
    (f := fun t => t) continuousOn_id
  rw [cfc_id' ℝ R hR.isSelfAdjoint] at hid
  apply (map_eq_zero_iff R (lowerResolvent_injective hA (sub_one_lt m) hm)).mp
  apply hid.mpr
  apply hz.mono
  intro r hr
  by_contra h
  have hp := lt_of_le_of_ne' (spectrum_nonneg_of_nonneg hR r.property) h
  rw [heatResolventFunction_of_pos _ hβ hp] at hr
  exact (Real.exp_pos _).ne' hr

/-- On a nontrivial Hilbert space the heat operator is nonzero. -/
theorem heatOperator_ne_zero [Nontrivial H]
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    heatOperator A hA hm hβ ≠ 0 :=
  fun h => LinearMap.ne_zero_of_injective (f := (heatOperator A hA hm hβ).toLinearMap)
    (heatOperator_injective hA hm hβ) (congrArg ContinuousLinearMap.toLinearMap h)

end

end LinearPMap
