import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolventCalculus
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

private def heatResolventFunction (a : ℝ) {β : ℝ} (_hβ : 0 < β) (r : ℝ) : ℝ :=
  Real.exp (-β * a) * expNegInvGlue (r / β)

private theorem continuous_heatResolventFunction (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous (heatResolventFunction a hβ) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const _))

private theorem heatResolventFunction_of_pos (a : ℝ) (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    heatResolventFunction a hβ r = Real.exp (-β * (a + r⁻¹)) := by
  rw [heatResolventFunction, expNegInvGlue, ite_eq_right (div_pos hr hβ).not_ge,
    ← Real.exp_add, inv_div, div_eq_mul_inv]
  congr 1
  ring

private theorem heatResolventFunction_of_nonpos (a : ℝ) (hβ : 0 < β)
    {r : ℝ} (hr : r ≤ 0) : heatResolventFunction a hβ r = 0 := by
  rw [heatResolventFunction, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hβ.le),
    mul_zero]

private theorem sub_one_lt (m : ℝ) : m - 1 < m := sub_lt_self m zero_lt_one

/-- Bounded heat operator at positive inverse temperature for a self-adjoint
partial operator with explicit form lower bound. -/
def heatOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {m β : ℝ} (hm : HasFormLowerBound A m) (hβ : 0 < β) : H →L[ℂ] H :=
  cfc (heatResolventFunction (m - 1) hβ) (lowerResolvent A hA (sub_one_lt m) hm)

/-- Transport the heat multiplier from the smaller resolvent anchor to the
larger one using the first resolvent identity. See [Teschl, §2.4, Eq. (2.81)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=87). -/
private theorem heat_cfc_change_anchor
    (hA : IsSelfAdjoint A) (hβ : 0 < β) {a b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m)
    (hb : b < n) (hn : HasFormLowerBound A n) (hba : b ≤ a) :
    cfc (heatResolventFunction b hβ) (lowerResolvent A hA hb hn) =
      cfc (heatResolventFunction a hβ) (lowerResolvent A hA ha hm) := by
  let R := lowerResolvent A hA ha hm
  let S := lowerResolvent A hA hb hn
  let d : ℝ → ℝ := fun r => 1 + (a - b) * r
  let g := anchorCoordinate hba
  have hR0 := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hm)
  have hR := hR0.isSelfAdjoint
  have hdpos (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < d r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hba) (spectrum_nonneg_of_nonneg hR0 hr))
  have hS : S = cfc g R := lowerResolvent_eq_cfc_of_anchor_le hA ha hm hb hn hba
  change cfc (heatResolventFunction b hβ) S = cfc (heatResolventFunction a hβ) R
  rw [hS, ← cfc_comp (heatResolventFunction b hβ) g R hR (continuous_heatResolventFunction _ hβ).continuousOn
    (continuous_anchorCoordinate hba).continuousOn]
  apply cfc_congr
  intro r hr
  obtain hz | hp := (spectrum_nonneg_of_nonneg hR0 hr).eq_or_lt
  · subst r
    change heatResolventFunction b hβ (g 0) = heatResolventFunction a hβ 0
    rw [show g 0 = 0 by simp [g, anchorCoordinate], heatResolventFunction_of_nonpos _ hβ le_rfl,
      heatResolventFunction_of_nonpos _ hβ le_rfl]
  · have hg : g r = r / d r := anchorCoordinate_eq hba hp.le
    have hpos : 0 < g r := hg.symm ▸ div_pos hp (hdpos r hr)
    have he : b + (g r)⁻¹ = a + r⁻¹ := by
      rw [hg, inv_div]
      dsimp only [d]
      field_simp [hp.ne']
      ring
    change heatResolventFunction b hβ (g r) = heatResolventFunction a hβ r
    rw [heatResolventFunction_of_pos _ hβ hpos, heatResolventFunction_of_pos _ hβ hp, he]

private theorem heatOperator_eq_cfc_heatResolventFunction
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {b n : ℝ} (hb : b < n) (hn : HasFormLowerBound A n) :
    heatOperator A hA hm hβ =
      cfc (heatResolventFunction b hβ) (lowerResolvent A hA hb hn) := by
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

private theorem norm_lowerResolvent_sub_one_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) :
    ‖lowerResolvent A hA (sub_one_lt m) hm‖ ≤ 1 := by
  simpa only [sub_sub_cancel, inv_one] using norm_lowerResolvent_le hA (sub_one_lt m) hm

/-- The heat operator respects the supplied lower form bound, in operator order. -/
theorem heatOperator_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    heatOperator A hA hm hβ ≤ Real.exp (-β * m) • (1 : H →L[ℂ] H) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  have hb : ‖R‖ ≤ 1 := norm_lowerResolvent_sub_one_le hA hm
  have hs (r : ℝ) (hr : r ∈ spectrum ℝ R) :
      heatResolventFunction (m - 1) hβ r ≤ Real.exp (-β * m) := by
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
  exact cfc_le_algebraMap _ _ R hs (continuous_heatResolventFunction _ hβ).continuousOn hR

/-- The heat discarded by a sharp occupied-energy cutoff is at most the Boltzmann
factor at the cut in operator norm. No compactness, basis or trace assumption is used.
The zero resolvent coordinate represents infinite energy and contributes zero. -/
theorem norm_heatOperator_mul_one_sub_gapProjection_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    {a μ : ℝ} (ha : a < m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm)) :
    ‖heatOperator A hA hm hβ * (1 - gapProjection A hA ha hm hμ hg)‖ ≤
      Real.exp (-β * μ) := by
  let R := lowerResolvent A hA ha hm
  let f := fun s : ℝ => if s < -((μ - a)⁻¹) then (1 : ℝ) else 0
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have hf : ContinuousOn f ((-·) '' spectrum ℝ R) := by
    rw [← cfc_map_spectrum _ R hR continuous_neg.continuousOn, cfc_neg_id (R := ℝ) R hR]
    exact ContinuousLinearMap.continuousOn_belowGap hg
  have hfn : ContinuousOn (fun r : ℝ => f (-r)) (spectrum ℝ R) :=
    hf.comp continuous_neg.continuousOn (Set.mapsTo_image _ _)
  rw [heatOperator_eq_cfc_heatResolventFunction hA hm hβ ha hm]
  change ‖cfc (heatResolventFunction a hβ) R * (1 - cfc f (-R))‖ ≤ _
  rw [← cfc_comp_neg f R hf hR, ← cfc_one ℝ R, ← cfc_sub (1 : ℝ → ℝ) (fun r => f (-r)) R continuousOn_const hfn]
  simp only [Pi.one_apply]
  rw [← cfc_mul (heatResolventFunction a hβ) (fun r : ℝ => 1 - f (-r)) R
      (continuous_heatResolventFunction a hβ).continuousOn (continuousOn_const.sub hfn)]
  apply norm_cfc_le (Real.exp_nonneg _)
  intro r _
  by_cases hr : 0 < r
  · rw [heatResolventFunction_of_pos _ hβ hr]
    by_cases hcut : (μ - a)⁻¹ < r
    · simp [f, neg_lt_neg_iff, hcut, Real.exp_nonneg]
    · have he : μ - a ≤ r⁻¹ := by
        simpa using inv_anti₀ hr (le_of_not_gt hcut)
      simp only [f, neg_lt_neg_iff, ite_eq_right hcut, sub_zero, mul_one,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [he]) (neg_nonpos.mpr hβ.le))
  · rw [heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hr), zero_mul, norm_zero]
    exact Real.exp_nonneg _

private theorem norm_heatOperator_mul_lowerResolvent_sub_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    ‖heatOperator A hA hm hβ * lowerResolvent A hA (sub_one_lt m) hm -
        lowerResolvent A hA (sub_one_lt m) hm‖ ≤ ‖Real.exp (-β * (m - 1)) - 1‖ + β := by
  let a := m - 1
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let f := heatResolventFunction a hβ
  have hR := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  have hf : Continuous f := continuous_heatResolventFunction _ hβ
  have hb : ‖R‖ ≤ 1 := norm_lowerResolvent_sub_one_le hA hm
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
  have _ht (z : Set.Ioi (0 : ℝ) × spectrum ℝ R) : z.1.val ≠ 0 := z.1.2.ne'
  let f : C(Set.Ioi (0 : ℝ) × spectrum ℝ R, ℝ) :=
    ⟨fun z => heatResolventFunction (m - 1) z.1.2 z.2, by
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
  exact cfc_apply _ R hR (continuous_heatResolventFunction _ t.2).continuousOn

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
  let f := heatResolventFunction a hβ
  have hR : IsSelfAdjoint R := (lowerResolvent_isPositive hA ha hn).isSelfAdjoint
  have hf : ContinuousOn f (spectrum ℝ R) := (continuous_heatResolventFunction _ hβ).continuousOn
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
    have hne (r : spectrum ℝ R) : (r : ℝ) ≠ 0 := fun h => hz (h ▸ r.2)
    have hne' (z : ℝ × spectrum ℝ R) : (z.2 : ℝ) ≠ 0 := hne _
    let f : C(ℝ × spectrum ℝ R, ℝ) :=
      ⟨fun z => Real.exp (-z.1 * (a + (z.2 : ℝ)⁻¹)), by
        have hr : Continuous (fun z : ℝ × spectrum ℝ R => (z.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        exact Real.continuous_exp.comp (continuous_fst.neg.mul (continuous_const.add
          (hr.inv₀ hne')))⟩
    have hc : Continuous (fun t => cfcHom hR0.isSelfAdjoint (f.curry t)) :=
      (cfcHom_continuous hR0.isSelfAdjoint).comp f.curry.continuous
    refine hc.continuousAt.continuousWithinAt.congr (fun t ht => ?_) ?_
    · rw [hKt t ht, heatOperator_eq_cfc_heatResolventFunction hA hm ht ha hn,
        cfc_apply _ R hR0.isSelfAdjoint (continuous_heatResolventFunction _ ht).continuousOn]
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

private theorem abs_exp_sub_one_sub_id_le_of_le_one {z : ℝ} (hz : z ≤ 1) :
    |Real.exp z - 1 - z| ≤ |z| ^ 2 := by
  by_cases h : |z| ≤ 1
  · simpa only [sq_abs] using Real.abs_exp_sub_one_sub_id_le h
  have hneg : z < -1 := by
    by_contra! hneg
    exact h (abs_le.mpr ⟨hneg, hz⟩)
  have he := Real.exp_le_one_iff.mpr (show z ≤ 0 by linarith)
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp z]), sq_abs]
  nlinarith only [he, mul_nonneg (show 0 ≤ -z by linarith) (show 0 ≤ -z - 1 by linarith)]

private theorem heatGeneratorSymbol_mul_bound {a t r : ℝ}
    (ht : 0 < t) (hsmall : t * (|a| + 1) ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ‖(t⁻¹ * (heatResolventFunction a ht r * r - r) + (a * r + 1)) * r‖ ≤
      t * (|a| + 1) ^ 2 := by
  obtain rfl | hr₀ := hr.eq_or_lt
  · simp only [mul_zero, norm_zero]
    positivity
  let z := -t * (a + r⁻¹)
  have hz : z ≤ 1 := calc
    z = t * (-(a + r⁻¹)) := by dsimp [z]; ring
    _ ≤ t * (|a| + 1) := mul_le_mul_of_nonneg_left
      (by linarith only [neg_le_abs a, inv_nonneg.mpr hr]) ht.le
    _ ≤ 1 := hsmall
  have hzr : |z| * r ≤ t * (|a| + 1) := calc
    _ = t * (|a + r⁻¹| * r) := by
      rw [show z = -t * (a + r⁻¹) from rfl, abs_mul, abs_neg, abs_of_pos ht, mul_assoc]
    _ ≤ t * ((|a| + r⁻¹) * r) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by simpa only [abs_of_pos (inv_pos.mpr hr₀)] using abs_add_le a r⁻¹) hr) ht.le
    _ ≤ _ := by
      rw [add_mul, inv_mul_cancel₀ hr₀.ne']
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) hr₁
  rw [heatResolventFunction_of_pos _ ht hr₀]
  have halg : (t⁻¹ * (Real.exp z * r - r) + (a * r + 1)) * r =
      t⁻¹ * (Real.exp z - 1 - z) * r ^ 2 := by
    dsimp only [z]
    field_simp [ht.ne', hr₀.ne']
    ring
  change ‖(t⁻¹ * (Real.exp z * r - r) + (a * r + 1)) * r‖ ≤ _
  rw [halg, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    Real.norm_of_nonneg (sq_nonneg r), Real.norm_eq_abs]
  calc
    _ ≤ t⁻¹ * |z| ^ 2 * r ^ 2 := by
      gcongr
      exact abs_exp_sub_one_sub_id_le_of_le_one hz
    _ = t⁻¹ * (|z| * r) ^ 2 := by ring
    _ ≤ t⁻¹ * (t * (|a| + 1)) ^ 2 := by gcongr
    _ = _ := by field_simp [ht.ne']

private def heatGeneratorError (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    (t : ℝ) : H →L[ℂ] H :=
  let R := lowerResolvent A hA (sub_one_lt m) hm
  if ht : 0 < t then t⁻¹ • (heatOperator A hA hm ht * R - R) + ((m - 1) • R + 1) else 0

private theorem norm_heatGeneratorError_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    {t : ℝ} (ht : 0 < t) (ht₁ : t * (|m - 1| + 1) ≤ 1) :
    ‖heatGeneratorError hA hm t‖ ≤ 3 * |m - 1| + 2 := by
  let a := m - 1
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let S := heatOperator A hA hm ht * R - R
  have hR : ‖R‖ ≤ 1 := norm_lowerResolvent_sub_one_le hA hm
  have ht' : |(-t) * a| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (by linarith : |a| ≤ |a| + 1) ht.le).trans ht₁
  have he : ‖Real.exp (-t * a) - 1‖ ≤ 2 * (t * |a|) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht] using Real.abs_exp_sub_one_le ht'
  have hS : ‖S‖ ≤ t * (2 * |a| + 1) :=
    (norm_heatOperator_mul_lowerResolvent_sub_le hA hm ht).trans (by
      linarith only [he])
  have hSa : ‖t⁻¹ • S‖ ≤ 2 * |a| + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr ht.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul])
  have hRa : ‖a • R + (1 : H →L[ℂ] H)‖ ≤ |a| + 1 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_apply_eq_self, one_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hR) hI
  rw [heatGeneratorError, dite_eq_left ht]
  change ‖t⁻¹ • S + (a • R + 1)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hSa hRa).trans (by dsimp [a]; ring_nf; rfl))

private theorem norm_heatGeneratorError_mul_lowerResolvent_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    {t : ℝ} (ht : 0 < t) (ht₁ : t * (|m - 1| + 1) ≤ 1) :
    ‖heatGeneratorError hA hm t * lowerResolvent A hA (sub_one_lt m) hm‖ ≤
      t * (|m - 1| + 1) ^ 2 := by
  let a := m - 1
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let f := heatResolventFunction a ht
  let d : ℝ → ℝ := fun r => f r * r - r
  let g : ℝ → ℝ := fun r => t⁻¹ * d r + (a * r + 1)
  have hR0 : 0 ≤ R :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA (sub_one_lt m) hm)
  have hR := hR0.isSelfAdjoint
  have hf : Continuous f := continuous_heatResolventFunction _ ht
  have hfr : Continuous (fun r : ℝ => f r * r) := hf.mul continuous_id
  have hd : Continuous d := hfr.sub continuous_id
  have ha : Continuous (fun r : ℝ => a * r) := continuous_const.mul continuous_id
  have hb : Continuous (fun r : ℝ => a * r + 1) := ha.add continuous_const
  have hs : Continuous (fun r : ℝ => t⁻¹ * d r) := continuous_const.mul hd
  have hg : Continuous g := hs.add hb
  have heq : heatGeneratorError hA hm t = cfc g R := by
    rw [heatGeneratorError, dite_eq_left ht]
    change t⁻¹ • (cfc f R * R - R) + (a • R + 1) = cfc g R
    change _ = cfc (fun r : ℝ => t⁻¹ * d r + (a * r + 1)) R
    rw [cfc_add R _ _ hs.continuousOn hb.continuousOn,
      cfc_const_mul _ d R hd.continuousOn, cfc_add_const (1 : ℝ) (fun r : ℝ => a * r) R
        ha.continuousOn hR, cfc_const_mul_id a R hR, map_one]
    change _ = t⁻¹ • cfc (fun r : ℝ => f r * r - r) R + (a • R + 1)
    rw [cfc_sub _ (fun r : ℝ => r) R hfr.continuousOn continuousOn_id,
      cfc_mul f (fun r : ℝ => r) R hf.continuousOn continuousOn_id, cfc_id' ℝ R hR]
  change ‖heatGeneratorError hA hm t * R‖ ≤ _
  rw [heq]
  have hc : cfc g R * R = cfc (fun r : ℝ => g r * r) R := calc
    _ = cfc g R * cfc (fun r : ℝ => r) R := by rw [cfc_id' ℝ R hR]
    _ = _ := (cfc_mul _ _ R hg.continuousOn continuousOn_id).symm
  rw [hc]
  refine norm_cfc_le (by positivity) fun r hr => ?_
  have hnorm : r ≤ 1 := (Real.le_norm_self _).trans
    ((quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ R hr)).trans
      (norm_lowerResolvent_sub_one_le hA hm))
  exact heatGeneratorSymbol_mul_bound ht ht₁ (spectrum_nonneg_of_nonneg hR0 hr) hnorm

private theorem tendsto_heatGeneratorError_apply
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (x : H) :
    Tendsto (fun t => heatGeneratorError hA hm t x) (𝓝[>] 0) (𝓝 0) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let B := |m - 1| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * B ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hB)] with t ht
    exact ⟨ht.1, (lt_div_iff₀ hB).mp (by simpa only [one_div] using ht.2) |>.le⟩
  have hRy (y : H) : Tendsto (fun t => heatGeneratorError hA hm t (R y)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t * B ^ 2 * ‖y‖) := by fun_prop
    have h0 : Tendsto (fun t : ℝ => t * B ^ 2 * ‖y‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
    filter_upwards [hs] with t ht
    exact ((heatGeneratorError hA hm t * R).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (norm_heatGeneratorError_mul_lowerResolvent_le hA hm ht.1 ht.2) (norm_nonneg y))
  have hR : DenseRange R := by
    intro y
    apply closure_mono (s := (A.domain : Set H)) _ (hA.dense_domain y)
    intro z hz
    exact ⟨A ⟨z, hz⟩ - ((m - 1 : ℝ) : ℂ) • z,
      lowerResolvent_apply_shift hA (sub_one_lt m) hm ⟨z, hz⟩⟩
  let M := 3 * |m - 1| + 2
  have hM : 0 < M := by dsimp [M]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, ⟨y, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp (hR x)
    ((ε / 2) / M) (div_pos (half_pos hε) hM)
  rw [dist_eq_norm, lt_div_iff₀ hM, mul_comm] at hxy
  filter_upwards [hs, Metric.tendsto_nhds.mp (hRy y) (ε / 2) (half_pos hε)] with t ht hy
  rw [dist_zero_right] at hy ⊢
  have hb : ‖heatGeneratorError hA hm t (x - R y)‖ ≤ M * ‖x - R y‖ :=
    ((heatGeneratorError hA hm t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_heatGeneratorError_le hA hm ht.1 ht.2) (norm_nonneg _))
  calc
    ‖heatGeneratorError hA hm t x‖ ≤
        ‖heatGeneratorError hA hm t (x - R y)‖ + ‖heatGeneratorError hA hm t (R y)‖ := by
      rw [(heatGeneratorError hA hm t).map_sub]
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub
        (heatGeneratorError hA hm t x) (heatGeneratorError hA hm t (R y)) 0
    _ < ε := by linarith only [hb, hxy, hy]

/-- On the original domain, the right strong derivative at zero is
`-A x`. No compact resolvent, eigenbasis, or extra domain power is assumed. -/
theorem tendsto_heatOperator_differenceQuotient_zero
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (x : A.domain) :
    Tendsto (fun t : ℝ => t⁻¹ •
      ((if ht : 0 < t then heatOperator A hA hm ht else 1) (x : H) - (x : H)))
      (𝓝[>] 0) (𝓝 (-A x)) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  let u := A x - ((m - 1 : ℝ) : ℂ) • (x : H)
  have hu : R u = (x : H) := lowerResolvent_apply_shift hA (sub_one_lt m) hm x
  have h : Tendsto (fun t => heatGeneratorError hA hm t u - A x)
      (𝓝[>] 0) (𝓝 (-A x)) := by
    simpa only [zero_sub] using (tendsto_heatGeneratorError_apply hA hm u).sub
      (tendsto_const_nhds (x := A x))
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [heatGeneratorError, dite_eq_left hp, dite_eq_left hp]
  change (t⁻¹ • (heatOperator A hA hm hp * R - R) + ((m - 1) • R + 1)) u - A x = _
  rw [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, mul_apply_eq_comp, hu,
    _root_.add_apply, _root_.smul_apply, hu, one_apply_eq_self,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (m - 1), RCLike.ofReal_eq_complex_ofReal]
  dsimp only [u]
  abel

/-- After projection onto the occupied spectral subspace, the right strong derivative
of heat evolution at time zero acts on all inputs by a single bounded operator. The
unprojected heat derivative still requires its input to belong to the Hamiltonian domain.
This is a strong (vectorwise) limit, not an assertion of operator-norm convergence. -/
theorem exists_bounded_heatDerivative_gapProjection
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) {a μ : ℝ} (ha : a < m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm)) :
    let P := gapProjection A hA ha hm hμ hg
    ∃ G : H →L[ℂ] H, ∀ x : H,
      Tendsto (fun t : ℝ => t⁻¹ • ((if ht : 0 < t then heatOperator A hA hm ht else 1) (P x) - P x))
        (𝓝[>] 0) (𝓝 (G x)) := by
  let P := gapProjection A hA ha hm hμ hg
  obtain ⟨S, _, hS⟩ := gapProjection_shiftedEnergy hA ha hm hμ hg
  refine ⟨-(S + (a : ℂ) • P), ?_⟩
  intro x
  obtain ⟨hx, he⟩ := hS x
  have hd := tendsto_heatOperator_differenceQuotient_zero hA hm ⟨P x, hx⟩
  change A ⟨P x, hx⟩ - (a : ℂ) • P x = S x at he
  change Tendsto _ _ (𝓝 (-(S x + (a : ℂ) • P x)))
  rw [← sub_eq_iff_eq_add.mp he]
  exact hd

/-- The right strong derivative at zero exists exactly on the original
operator domain and equals `-A x` there. This identifies the generator in
[Engel–Nagel, Definition II.1.2](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf#page=65),
without extending the functional calculus to arbitrary Borel functions. -/
theorem tendsto_heatOperator_differenceQuotient_zero_iff
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (x v : H) :
    Tendsto (fun t : ℝ => t⁻¹ •
      ((if ht : 0 < t then heatOperator A hA hm ht else 1) x - x))
      (𝓝[>] 0) (𝓝 v) ↔ ∃ hx : x ∈ A.domain, v = -A ⟨x, hx⟩ := by
  constructor
  · intro h
    let a := m - 1
    let R := lowerResolvent A hA (sub_one_lt m) hm
    let y : A.domain := ⟨R x, lowerResolvent_mem_domain hA (sub_one_lt m) hm x⟩
    have hR : IsSelfAdjoint R := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
    have hcomm (t : ℝ) (ht : 0 < t) : Commute R (heatOperator A hA hm ht) := by
      let f := heatResolventFunction a ht
      change Commute R (cfc f R)
      nth_rewrite 1 [← cfc_id' ℝ R hR]
      exact cfc_commute_cfc id f R
    have hy := tendsto_heatOperator_differenceQuotient_zero hA hm y
    have hz := R.continuous.continuousAt.tendsto.comp h
    have he : R v = -A y := by
      apply tendsto_nhds_unique _ hy
      apply hz.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have hp : 0 < t := ht
      change R (t⁻¹ • ((if ht : 0 < t then heatOperator A hA hm ht else 1) x - x)) =
        t⁻¹ • ((if ht : 0 < t then heatOperator A hA hm ht else 1) (R x) - (R x))
      rw [dite_eq_left hp, RCLike.real_smul_eq_coe_smul (K := ℂ) (t⁻¹), R.map_smul, R.map_sub]
      exact congrArg (fun p : H →L[ℂ] H => ((t⁻¹ : ℝ) : ℂ) • (p x - R x)) (hcomm t hp).eq
    have hshift : A y - (a : ℂ) • R x = x :=
      apply_sub_smul_lowerResolvent hA (sub_one_lt m) hm x
    let z := -v - (a : ℂ) • x
    have hz' : R z = x := by
      dsimp only [z]
      rw [R.map_sub, R.map_neg, R.map_smul, he, neg_neg, hshift]
    have hx : x ∈ A.domain := hz' ▸ lowerResolvent_mem_domain hA (sub_one_lt m) hm z
    refine ⟨hx, ?_⟩
    have h₁ := apply_sub_smul_lowerResolvent hA (sub_one_lt m) hm z
    have h₂ : A ⟨x, hx⟩ - (a : ℂ) • x = z := by
      change A ⟨R z, _⟩ - (a : ℂ) • R z = z at h₁
      suffices A ⟨x, hx⟩ = A ⟨R z, lowerResolvent_mem_domain hA (sub_one_lt m) hm z⟩ by
        rw [this, ← hz']
        exact h₁
      exact congrArg A (Subtype.ext hz'.symm)
    dsimp only [z] at h₂
    have hfinal : A ⟨x, hx⟩ = -v := sub_left_inj.mp h₂
    rw [hfinal, neg_neg]
  · rintro ⟨hx, rfl⟩
    exact tendsto_heatOperator_differenceQuotient_zero hA hm ⟨x, hx⟩

/-- The bounded heat operator acts on every domain eigenvector by the
Boltzmann factor. No eigenbasis or trace-class assumption is needed. -/
theorem heatOperator_apply_of_eigenvector
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) :
    heatOperator A hA hm hβ (x : H) = (Real.exp (-β * E) : ℂ) • (x : H) := by
  by_cases hzero : (x : H) = 0
  · rw [hzero, (heatOperator A hA hm hβ).map_zero, smul_zero]
  let a := m - 1
  have ha : a < m := sub_one_lt m
  have hEa : 0 < E - a := sub_pos.mpr (ha.trans_le (hm.le_of_eigenvector x E hx hzero))
  let R := lowerResolvent A hA ha hm
  have hRx := lowerResolvent_apply_of_eigenvector hA ha hm x E hx hEa.ne'
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have he := cfc_apply_eigenvector hR
    (c := (E - a)⁻¹) hRx
    (continuous_heatResolventFunction a hβ)
  change cfc (heatResolventFunction a hβ) R (x : H) = _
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
  -- Extend the reciprocal constantly below the lower spectral bound.
  have hne (E : ℝ) : max E m - a ≠ 0 :=
    (sub_pos.mpr ((sub_one_lt m).trans_le (le_max_right E m))).ne'
  let f : ℝ → ℝ := fun E => (max E m - a)⁻¹
  have hB := isSelfAdjoint_of_boundedRealization A hA B hAB
  have hpos (E : ℝ) (hE : E ∈ spectrum ℝ B) : 0 < E - a :=
    sub_pos.mpr ((sub_one_lt m).trans_le (boundedRealization_spectrum_ge hA hm B hAB hE))
  have hf : ContinuousOn f (spectrum ℝ B) :=
    (((continuous_id.max continuous_const).sub continuous_const).inv₀ hne).continuousOn
  have hfE (E : ℝ) (hE : E ∈ spectrum ℝ B) : f E = (E - a)⁻¹ := by
    have _he := (hpos E hE).ne'
    unfold f
    rw [max_eq_left (boundedRealization_spectrum_ge hA hm B hAB hE)]
  have hsub : cfc (fun E : ℝ => E - a) B = B - algebraMap ℝ (H →L[ℂ] H) a := by
    rw [cfc_sub (fun E : ℝ => E) (fun _ => a) B continuousOn_id continuousOn_const,
      cfc_id' ℝ B hB, cfc_const a B hB]
  have hleft : cfc f B * (B - algebraMap ℝ (H →L[ℂ] H) a) = 1 := by
    rw [← hsub, ← cfc_mul f (fun E : ℝ => E - a) B hf (continuous_id.sub continuous_const).continuousOn,
      ← cfc_one ℝ B]
    apply cfc_congr
    intro E hE
    have he := (hpos E hE).ne'
    exact (congrArg (· * (E - a)) (hfE E hE)).trans (inv_mul_cancel₀ he)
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
  change cfc (heatResolventFunction a hβ) R = _
  rw [hR, ← cfc_comp _ _ B hB (continuous_heatResolventFunction a hβ).continuousOn hf]
  apply cfc_congr
  intro E hE
  have _he := (hpos E hE).ne'
  change heatResolventFunction a hβ (f E) = _
  rw [hfE E hE, heatResolventFunction_of_pos _ hβ (inv_pos.mpr (hpos E hE)), inv_inv,
    show a + (E - a) = E by ring]

/-- Positive times add under multiplication, without an exponential
series for an unbounded operator. -/
theorem heatOperator_add
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    heatOperator A hA hm (add_pos hβ hγ) =
      heatOperator A hA hm hβ * heatOperator A hA hm hγ := by
  unfold heatOperator
  rw [← cfc_mul _ _ _ (continuous_heatResolventFunction _ hβ).continuousOn
    (continuous_heatResolventFunction _ hγ).continuousOn]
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
    (continuous_heatResolventFunction (m - 1) hβ).continuousOn).mp hx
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
