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

/-- Bounded change of resolvent coordinate. Both lower bounds are imposed on the same
Hamiltonian domain; the smaller anchor is obtained by `r ↦ r/(1+(a-b)r)`.
See [Teschl, §2.4, Eq. (2.81)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=87). -/
theorem lowerResolvent_eq_cfc_of_anchor_le (hA : IsSelfAdjoint A) {b n : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m) (hb : b < n) (hn : HasFormLowerBound A n)
    (hba : b ≤ a) : lowerResolvent A hA hb hn =
      cfc (fun r : ℝ => r / (1 + (a - b) * r)) (lowerResolvent A hA ha hm) := by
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
  change S = cfc g R
  calc
    S = (cfc (fun r => (d r)⁻¹) R * cfc d R) * S := by rw [hinv, one_mul]
    _ = cfc (fun r => (d r)⁻¹) R * R := by rw [mul_assoc, hprod]
    _ = cfc (fun r => (d r)⁻¹) R * cfc (fun r : ℝ => r) R := by rw [cfc_id' ℝ R hR]
    _ = cfc g R := by
      rw [← cfc_mul (fun r => (d r)⁻¹) (fun r : ℝ => r) R hi continuousOn_id]
      exact cfc_congr fun r _ => by simp only [g, div_eq_mul_inv, mul_comm]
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
    rw [_root_.neg_apply, lowerResolvent_apply_of_eigenvector hA ha hm x E hx,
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
  let g := fun r : ℝ => r / (1 + (a - b) * r)
  let f := fun (t s : ℝ) => if s < -((μ - t)⁻¹) then (1 : ℝ) else 0
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have hR₀ := ContinuousLinearMap.nonneg_iff_isPositive.mpr (lowerResolvent_isPositive hA ha hm)
  have hd (r : ℝ) (hr : r ∈ spectrum ℝ R) : 0 < 1 + (a - b) * r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hba) (spectrum_nonneg_of_nonneg hR₀ hr))
  have hc : ContinuousOn g (spectrum ℝ R) := continuousOn_id.div
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun r hr => (hd r hr).ne'
  have hS : cfc (fun r => -(g r)) R = -S := by
    rw [cfc_neg, ← lowerResolvent_eq_cfc_of_anchor_le hA ha hm hb hn hba]
  have hSc : ContinuousOn (f b) ((fun r => -(g r)) '' spectrum ℝ R) := by
    rw [← cfc_map_spectrum (fun r => -(g r)) R hR hc.neg, hS]
    exact ContinuousLinearMap.continuousOn_belowGap hg'
  have hRc : ContinuousOn (f a) ((-·) '' spectrum ℝ R) := by
    rw [← cfc_map_spectrum _ R hR continuous_neg.continuousOn, cfc_neg_id (R := ℝ) R hR]
    exact ContinuousLinearMap.continuousOn_belowGap hg
  change cfc (f b) (-S) = cfc (f a) (-R)
  rw [← hS, ← cfc_comp (f b) (fun r => -(g r)) R hR hSc hc.neg, ← cfc_comp_neg _ R hRc hR]
  apply cfc_congr
  intro r hr
  have hiff : (μ - b)⁻¹ < g r ↔ (μ - a)⁻¹ < r := by
    dsimp only [g]
    rw [lt_div_iff₀ (hd r hr)]
    rw [show (μ - b)⁻¹ * (1 + (a - b) * r) = (1 + (a - b) * r) / (μ - b) by ring,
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

end

end LinearPMap
