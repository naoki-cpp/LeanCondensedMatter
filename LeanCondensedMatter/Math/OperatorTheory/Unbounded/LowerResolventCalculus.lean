import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolvent

set_option linter.style.header false

/-!
# Lower-resolvent calculus and sharp energy cutoffs

For a lower-bounded self-adjoint Hamiltonian, the signed bounded resolvent coordinate
`s = -(E - a)⁻¹` is increasing in energy. The strict Fermi step is therefore the indicator
of `s < -(μ-a)⁻¹` and is zero at `s = 0` (the possible infinite-energy accumulation).
Only continuity on the bounded spectrum is used, not a Borel calculus at a spectral jump.
-/

namespace LinearPMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {a m μ : ℝ}

theorem anchorDenominator_pos {b : ℝ} (hba : b ≤ a) (r : ℝ) :
    0 < 1 + (a - b) * |r| :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hba) (abs_nonneg r))

/-- Continuous extension of the resolvent coordinate from the nonnegative spectrum. -/
def anchorCoordinate {b : ℝ} (hba : b ≤ a) (r : ℝ) : ℝ :=
  have _hd := anchorDenominator_pos hba r
  r / (1 + (a - b) * |r|)

theorem continuous_anchorCoordinate {b : ℝ} (hba : b ≤ a) :
    Continuous (anchorCoordinate hba) :=
  continuous_id.div (continuous_const.add (continuous_const.mul continuous_abs))
    fun r => (anchorDenominator_pos hba r).ne'

theorem anchorCoordinate_eq {b r : ℝ} (hba : b ≤ a) (hr : 0 ≤ r) :
    anchorCoordinate hba r = r / (1 + (a - b) * r) := by
  have _hd : 0 < 1 + (a - b) * r := by simpa only [abs_of_nonneg hr] using anchorDenominator_pos hba r
  simp only [anchorCoordinate, abs_of_nonneg hr]

/-- Bounded change of resolvent coordinate. Both lower bounds are imposed on the same
Hamiltonian domain; the smaller anchor is obtained by `r ↦ r/(1+(a-b)r)`.
See [Teschl, §2.4, Eq. (2.81)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=87). -/
theorem lowerResolvent_eq_cfc_of_anchor_le (hA : IsSelfAdjoint A) {b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m) (hb : b < n) (hn : HasFormLowerBound A n)
    (hba : b ≤ a) : lowerResolvent A hA hb hn =
      cfc (anchorCoordinate hba) (lowerResolvent A hA ha hm) := by
  let R := lowerResolvent A hA ha hm
  let S := lowerResolvent A hA hb hn
  let d : ℝ → ℝ := fun r => 1 + (a - b) * r
  let g := anchorCoordinate hba
  have hR0 := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hm)
  have hR := hR0.isSelfAdjoint
  have hd : Continuous d := continuous_const.add (continuous_const.mul continuous_id)
  have hdpos (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < d r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hba) (spectrum_nonneg_of_nonneg hR0 hr))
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
  change S = cfc g R
  apply (isUnit_cfc d R hd.continuousOn hR fun r hr => (hdpos r hr).ne').mul_left_cancel
  rw [hprod, ← cfc_mul d g R hd.continuousOn
    (continuous_anchorCoordinate hba).continuousOn]
  refine (cfc_id' ℝ R hR).symm.trans (cfc_congr fun r hr => ?_)
  change r = d r * anchorCoordinate hba r
  have _hd := hdpos r hr
  rw [anchorCoordinate_eq hba (spectrum_nonneg_of_nonneg hR0 hr)]
  change r = d r * (r / d r)
  rw [mul_comm, div_mul_cancel₀ _ (hdpos r hr).ne']

/-- The bounded occupied-state projection at a specified lower-resolvent anchor. The
threshold must lie above the anchor, with its image outside the resolvent spectrum. -/
def gapProjection (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (_hμ : a < μ)
    (_hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm)) : H →L[ℂ] H :=
  cfc (fun s : ℝ => if s < -((μ - a)⁻¹) then (1 : ℝ) else 0) (-lowerResolvent A hA ha hm)

theorem gapProjection_isStarProjection (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm)) :
    IsStarProjection (gapProjection A hA ha hm hμ hg) :=
  ContinuousLinearMap.isStarProjection_cfc_belowGap
    (lowerResolvent_isPositive hA ha hm).isSelfAdjoint.neg hg

/-- On the original domain this is the identity on occupied eigenstates and annihilates
unoccupied ones. No discreteness of the spectrum or choice of eigenbasis is needed. -/
theorem gapProjection_apply_of_eigenvector (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm))
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) :
    gapProjection A hA ha hm hμ hg (x : H) = if E < μ then (x : H) else 0 := by
  by_cases hx₀ : (x : H) = 0
  · simp [hx₀]
  have hE := sub_pos.mpr (ha.trans_le (hm.le_of_eigenvector x E hx hx₀))
  have hRx : (-lowerResolvent A hA ha hm) (x : H) = ((-((E - a)⁻¹) : ℝ) : ℂ) • (x : H) := by
    rw [_root_.neg_apply, lowerResolvent_apply_of_eigenvector hA ha hm x E hx hE.ne',
      Complex.ofReal_neg, neg_smul]
  have he := cfc_apply_eigenvector_of_continuousOn (lowerResolvent_isPositive hA ha hm).isSelfAdjoint.neg
    hRx (ContinuousLinearMap.continuousOn_belowGap hg)
  have hcut : -((E - a)⁻¹) < -((μ - a)⁻¹) ↔ E < μ := by
    rw [neg_lt_neg_iff, inv_lt_inv₀ (sub_pos.mpr hμ) hE, sub_lt_sub_iff_right]
  rw [gapProjection, he]
  by_cases h : E < μ <;> simp [hcut, h]

private theorem gapProjection_change_anchor (hA : IsSelfAdjoint A) {b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm))
    (hb : b < n) (hn : HasFormLowerBound A n) (hbμ : b < μ)
    (hg' : -((μ - b)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA hb hn)) (hba : b ≤ a) :
    gapProjection A hA hb hn hbμ hg' = gapProjection A hA ha hm hμ hg := by
  let R := lowerResolvent A hA ha hm
  let S := lowerResolvent A hA hb hn
  let g := anchorCoordinate hba
  let f := fun (t s : ℝ) => if s < -t then (1 : ℝ) else 0
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have hR₀ := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hm)
  have hd (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < 1 + (a - b) * r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hba) (spectrum_nonneg_of_nonneg hR₀ hr))
  have hc : ContinuousOn g (spectrum ℝ R) := (continuous_anchorCoordinate hba).continuousOn
  have hS : cfc (fun r => -(g r)) R = -S := by
    rw [cfc_neg, ← lowerResolvent_eq_cfc_of_anchor_le hA ha hm hb hn hba]
  have hSc : ContinuousOn (f ((μ - b)⁻¹)) ((fun r => -(g r)) '' spectrum ℝ R) := by
    rw [← cfc_map_spectrum (fun r => -(g r)) R hR hc.neg, hS]
    exact ContinuousLinearMap.continuousOn_belowGap hg'
  have hRc : ContinuousOn (f ((μ - a)⁻¹)) ((-·) '' spectrum ℝ R) := by
    rw [← cfc_map_spectrum _ R hR continuous_neg.continuousOn, cfc_neg_id (R := ℝ) R hR]
    exact ContinuousLinearMap.continuousOn_belowGap hg
  change cfc (f ((μ - b)⁻¹)) (-S) = cfc (f ((μ - a)⁻¹)) (-R)
  rw [← hS, ← cfc_comp (f ((μ - b)⁻¹)) (fun r => -(g r)) R hR hSc hc.neg, ← cfc_comp_neg _ R hRc hR]
  apply cfc_congr
  intro r hr
  have hiff : (μ - b)⁻¹ < g r ↔ (μ - a)⁻¹ < r := by
    have _hd := hd r hr
    rw [show g r = _ from anchorCoordinate_eq hba (spectrum_nonneg_of_nonneg hR₀ hr),
      lt_div_iff₀ (hd r hr)]
    rw [show (μ - b)⁻¹ * (1 + (a - b) * r) = (1 + (a - b) * r) / (μ - b) by rw [mul_comm, div_eq_mul_inv],
      div_lt_iff₀ (sub_pos.mpr hbμ), ← one_div, div_lt_iff₀ (sub_pos.mpr hμ)]
    constructor <;> intro h <;> nlinarith only [h]
  simp only [Function.comp_apply, f, neg_lt_neg_iff, hiff]

/-- Any two admissible anchors of the same Hamiltonian give the same projection, including
for operators with continuous spectrum. The gap is expressed in each bounded coordinate. -/
theorem gapProjection_eq_of_anchor (hA : IsSelfAdjoint A) {b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm))
    (hb : b < n) (hn : HasFormLowerBound A n) (hbμ : b < μ)
    (hg' : -((μ - b)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA hb hn)) :
    gapProjection A hA ha hm hμ hg = gapProjection A hA hb hn hbμ hg' := by
  rcases le_total a b with hab | hba
  · exact gapProjection_change_anchor hA hb hn hbμ hg' ha hm hμ hg hab
  · exact (gapProjection_change_anchor hA ha hm hμ hg hb hn hbμ hg' hba).symm


/-- The shifted energy on the entire occupied subspace is bounded by the distance from
the lower-resolvent anchor to the cut. In particular **every** projected vector belongs
to the original Hamiltonian domain; neither pure-point spectrum nor a core of eigenvectors
is required. The cutoff separates its support from the infinite-energy coordinate zero. -/
theorem gapProjection_shiftedEnergy (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm)) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ μ - a ∧ ∀ x : H,
      ∃ hx : gapProjection A hA ha hm hμ hg x ∈ A.domain,
        A ⟨_, hx⟩ - (a : ℂ) • gapProjection A hA ha hm hμ hg x = S x := by
  let R := lowerResolvent A hA ha hm
  let c := -((μ - a)⁻¹)
  let f := fun s : ℝ => if s < c then (1 : ℝ) else 0
  have hc : c < 0 := neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr hμ))
  have hmin (s : ℝ) : min s c ≠ 0 := ((min_le_right s c).trans_lt hc).ne
  let g := fun s : ℝ => -(min s c)⁻¹ * f s
  have hf : ContinuousOn f (spectrum ℝ (-R)) := ContinuousLinearMap.continuousOn_belowGap hg
  have hg' : ContinuousOn g (spectrum ℝ (-R)) := by
    apply ContinuousOn.mul _ hf
    exact ((continuous_id.min continuous_const).continuousOn.inv₀
      fun s _ => hmin s).neg
  have hfac : R * cfc g (-R) = cfc f (-R) := by
    have hid : cfc (fun s : ℝ => -s) (-R) = R := by
      rw [cfc_neg_id (R := ℝ) (-R) (lowerResolvent_isPositive hA ha hm).isSelfAdjoint.neg, neg_neg]
    nth_rewrite 1 [← hid]
    rw [← cfc_mul _ _ (-R) continuous_neg.continuousOn hg']
    apply cfc_congr
    intro s _
    by_cases hs : s < c
    · simp [g, f, hs, min_eq_left hs.le, (hs.trans hc).ne]
    · simp [g, f, hs]
  refine ⟨cfc g (-R), ?_, ?_⟩
  · apply norm_cfc_le (sub_nonneg.mpr hμ.le)
    intro s _
    by_cases hs : s < c
    · simp only [g, f, hs, ite_true, min_eq_left hs.le, mul_one, norm_neg, Real.norm_eq_abs,
        abs_inv, abs_of_neg (hs.trans hc)]
      have hs' : (μ - a)⁻¹ ≤ -s := by simpa [c] using (neg_le_neg hs.le)
      have := (inv_anti₀ (inv_pos.mpr (sub_pos.mpr hμ)) hs')
      simpa using this
    · simp [g, f, hs, sub_nonneg.mpr hμ.le]
  · intro x
    let y := cfc g (-R) x
    have hxy : R y = gapProjection A hA ha hm hμ hg x :=
      congrArg (fun T : H →L[ℂ] H => T x) hfac
    have hx := hxy ▸ lowerResolvent_mem_domain hA ha hm y
    refine ⟨hx, ?_⟩
    have he := apply_sub_smul_lowerResolvent hA ha hm y
    change A ⟨R y, _⟩ - (a : ℂ) • R y = y at he
    have heq : (⟨_, hx⟩ : A.domain) = ⟨R y, lowerResolvent_mem_domain hA ha hm y⟩ :=
      Subtype.ext hxy.symm
    rw [heq, ← hxy]
    exact he

/-- The occupied projection intertwines the Hamiltonian on its original domain.
The membership proof is explicit because the unbounded Hamiltonian cannot be applied
to an arbitrary Hilbert-space vector. -/
theorem gapProjection_apply_hamiltonian (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm))
    (x : A.domain) :
    ∃ hx : gapProjection A hA ha hm hμ hg (x : H) ∈ A.domain,
      A ⟨_, hx⟩ = gapProjection A hA ha hm hμ hg (A x) := by
  let R := lowerResolvent A hA ha hm
  let P := gapProjection A hA ha hm hμ hg
  have hR : IsSelfAdjoint R := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have hc : Commute R P := by
    let f := fun s : ℝ => if s < -((μ - a)⁻¹) then (1 : ℝ) else 0
    change Commute R (cfc f (-R))
    have hid : cfc (fun s : ℝ => -s) (-R) = R := by
      rw [cfc_neg_id (R := ℝ) (-R) hR.neg, neg_neg]
    nth_rewrite 1 [← hid]
    exact cfc_commute_cfc _ _ _
  let y := A x - (a : ℂ) • (x : H)
  have hp : R (P y) = P (x : H) := calc
    R (P y) = P (R y) := congrArg (fun T : H →L[ℂ] H => T y) hc.eq
    _ = P (x : H) := congrArg P (lowerResolvent_apply_shift hA ha hm x)
  have hx := hp ▸ lowerResolvent_mem_domain hA ha hm (P y)
  refine ⟨hx, ?_⟩
  have he := apply_sub_smul_lowerResolvent hA ha hm (P y)
  change A ⟨R (P y), _⟩ - (a : ℂ) • R (P y) = P y at he
  have hdom : (⟨_, hx⟩ : A.domain) = ⟨R (P y), lowerResolvent_mem_domain hA ha hm (P y)⟩ :=
    Subtype.ext hp.symm
  change A ⟨P (x : H), hx⟩ = P (A x)
  suffices A ⟨P (x : H), hx⟩ - (a : ℂ) • P (x : H) =
      P (A x) - (a : ℂ) • P (x : H) from sub_left_inj.mp this
  calc
    _ = A ⟨R (P y), _⟩ - (a : ℂ) • R (P y) :=
      congrArg₂ (· - ·) (congrArg A hdom) (congrArg ((a : ℂ) • ·) hp.symm)
    _ = P y := he
    _ = _ := by dsimp only [y]; rw [P.map_sub, P.map_smul]

end

end LinearPMap
