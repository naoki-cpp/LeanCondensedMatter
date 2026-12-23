import LeanCondensedMatter.Math.OperatorTheory.Unbounded.BoundedResolvent
import Mathlib.Analysis.InnerProductSpace.Positive

set_option linter.style.header false

/-!
# The positive resolvent below a lower form bound

For a self-adjoint partial operator with `A ≥ m I` on its domain, the inverse
`(A - a I)⁻¹` for `a < m` is bounded by `(m - a)⁻¹` and is positive.
This is the **negative** of the resolvent in the convention `(a I - A)⁻¹`.
-/

namespace LinearPMap

noncomputable section

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A form lower bound on the original operator domain, with no boundedness
assumption on the operator. -/
def HasFormLowerBound (A : H →ₗ.[ℂ] H) (m : ℝ) : Prop :=
  ∀ x : A.domain, m * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (A x)).re

variable {A : H →ₗ.[ℂ] H} {a m : ℝ}

private theorem lowerShift_inner_bound (hm : HasFormLowerBound A m) (x : A.domain) :
    (m - a) * ‖(x : H)‖ ^ 2 ≤
      (inner ℂ (x : H) (A x - (a : ℂ) • (x : H))).re := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
  change (m - a) * ‖(x : H)‖ ^ 2 ≤
    (inner ℂ (x : H) (A x)).re - (((a : ℂ) * (‖(x : H)‖ : ℂ) ^ 2).re)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h := hm x
  nlinarith only [h]

private theorem lowerShift_norm_bound (hm : HasFormLowerBound A m) (x : A.domain) :
    (m - a) * ‖(x : H)‖ ≤ ‖A x - (a : ℂ) • (x : H)‖ := by
  obtain hz | hp := eq_or_lt_of_le (norm_nonneg (x : H))
  · simp only [← hz, mul_zero, norm_nonneg]
  · apply (mul_le_mul_iff_of_pos_left hp).mp
    calc
      ‖(x : H)‖ * ((m - a) * ‖(x : H)‖) = (m - a) * ‖(x : H)‖ ^ 2 := by ring
      _ ≤ (inner ℂ (x : H) (A x - (a : ℂ) • (x : H))).re :=
        lowerShift_inner_bound hm x
      _ ≤ ‖(x : H)‖ * ‖A x - (a : ℂ) • (x : H)‖ :=
        re_inner_le_norm (𝕜 := ℂ) (x : H) (A x - (a : ℂ) • (x : H))

variable [CompleteSpace H]

private def lowerShiftEquiv
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) :
    A.domain ≃ₗ[ℂ] H := by
  have hb (x : A.domain) :
      (m - a) * ‖(x : H)‖ ≤ ‖shiftDomainMap A (a : ℂ) x‖ := by
    change (m - a) * ‖(x : H)‖ ≤ ‖(a : ℂ) • (x : H) - A x‖
    rw [norm_sub_rev]
    exact lowerShift_norm_bound hm x
  have hj := isSelfAdjoint_shiftDomainMap_bijective_of_bound hA (sub_pos.mpr ha) hb
    (by simpa only [Complex.star_def, Complex.conj_ofReal] using
      shiftDomainMap_injective_of_bound (sub_pos.mpr ha) hb)
  refine LinearEquiv.ofBijective (-shiftDomainMap A (a : ℂ)) ⟨?_, ?_⟩
  · intro x y he
    exact hj.1 (neg_injective he)
  · intro y
    obtain ⟨x, hx⟩ := hj.2 (-y)
    exact ⟨x, show -(shiftDomainMap A (a : ℂ) x) = y by rw [hx, neg_neg]⟩

private theorem lowerShiftEquiv_apply
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m)
    (x : A.domain) :
    lowerShiftEquiv hA ha hm x = A x - (a : ℂ) • (x : H) := by
  change -((a : ℂ) • (x : H) - A x) = _
  exact neg_sub _ _

private theorem lowerShiftEquiv_inverse_bound
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) (y : H) :
    ‖((lowerShiftEquiv hA ha hm).symm y : H)‖ ≤ (m - a)⁻¹ * ‖y‖ := by
  let x := (lowerShiftEquiv hA ha hm).symm y
  have hy : A x - (a : ℂ) • (x : H) = y :=
    (lowerShiftEquiv_apply hA ha hm x).symm.trans ((lowerShiftEquiv hA ha hm).apply_symm_apply y)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (sub_pos.mpr ha)).mpr
    (by simpa only [hy, mul_comm] using lowerShift_norm_bound (a := a) hm x)

/-- The positive inverse `(A - a I)⁻¹`, with range in `D(A)`. -/
def lowerResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {a m : ℝ}
    (ha : a < m) (hm : HasFormLowerBound A m) : H →L[ℂ] H :=
  (A.domain.subtype.comp (lowerShiftEquiv hA ha hm).symm.toLinearMap).mkContinuous
    (m - a)⁻¹ (lowerShiftEquiv_inverse_bound hA ha hm)

theorem norm_lowerResolvent_le
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) :
    ‖lowerResolvent A hA ha hm‖ ≤ (m - a)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (sub_nonneg.mpr ha.le))
    (lowerShiftEquiv_inverse_bound hA ha hm)

theorem lowerResolvent_mem_domain
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) (y : H) :
    lowerResolvent A hA ha hm y ∈ A.domain :=
  ((lowerShiftEquiv hA ha hm).symm y).property

theorem lowerResolvent_apply_shift
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) (x : A.domain) :
    lowerResolvent A hA ha hm (A x - (a : ℂ) • (x : H)) = (x : H) := by
  rw [← lowerShiftEquiv_apply hA ha hm x]
  exact congrArg Subtype.val ((lowerShiftEquiv hA ha hm).symm_apply_apply x)

theorem apply_sub_smul_lowerResolvent
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) (y : H) :
    A ⟨lowerResolvent A hA ha hm y, lowerResolvent_mem_domain hA ha hm y⟩ -
      (a : ℂ) • lowerResolvent A hA ha hm y = y := by
  exact (lowerShiftEquiv_apply hA ha hm _).symm.trans
    ((lowerShiftEquiv hA ha hm).apply_symm_apply y)

theorem lowerResolvent_injective
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) :
    Function.Injective (lowerResolvent A hA ha hm) :=
  fun _ _ h => (lowerShiftEquiv hA ha hm).symm.injective (Subtype.ext h)

theorem lowerResolvent_isPositive
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m) :
    (lowerResolvent A hA ha hm).IsPositive := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using
      LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  constructor
  · intro x y
    let u : A.domain := ⟨_, lowerResolvent_mem_domain hA ha hm x⟩
    let v : A.domain := ⟨_, lowerResolvent_mem_domain hA ha hm y⟩
    change inner ℂ (u : H) y = inner ℂ x (v : H)
    have hx : A u - (a : ℂ) • (u : H) = x := apply_sub_smul_lowerResolvent hA ha hm x
    have hy : A v - (a : ℂ) • (v : H) = y := apply_sub_smul_lowerResolvent hA ha hm y
    rw [← hx, ← hy, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      congrArg (fun z : ℂ => z - (a : ℂ) * inner ℂ (u : H) (v : H)) (hs u v).symm
  · intro x
    let u : A.domain := ⟨_, lowerResolvent_mem_domain hA ha hm x⟩
    change 0 ≤ (inner ℂ (u : H) x).re
    have hx : A u - (a : ℂ) • (u : H) = x := apply_sub_smul_lowerResolvent hA ha hm x
    rw [← hx]
    exact (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)).trans (lowerShift_inner_bound hm u)

omit [CompleteSpace H] in
/-- On a nonzero domain eigenvector the certified form bound is an energy lower bound. -/
theorem HasFormLowerBound.le_of_eigenvector (hm : HasFormLowerBound A m)
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) (hx₀ : (x : H) ≠ 0) : m ≤ E := by
  have h := hm x
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  change m * ‖(x : H)‖ ^ 2 ≤ ((E : ℂ) * (‖(x : H)‖ : ℂ) ^ 2).re at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hx₀))).mp h

/-- The positive lower resolvent acts on a domain eigenvector by the reciprocal energy shift. -/
theorem lowerResolvent_apply_of_eigenvector (hA : IsSelfAdjoint A) (ha : a < m)
    (hm : HasFormLowerBound A m) (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) :
    lowerResolvent A hA ha hm (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • (x : H) := by
  by_cases hzero : (x : H) = 0
  · simp [hzero]
  have hEa := sub_pos.mpr (ha.trans_le (hm.le_of_eigenvector x E hx hzero))
  let R := lowerResolvent A hA ha hm
  have he := lowerResolvent_apply_shift hA ha hm x
  rw [hx, ← sub_smul, (lowerResolvent A hA ha hm).map_smul, ← Complex.ofReal_sub] at he
  calc
    R (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • ((↑(E - a) : ℂ) • R (x : H)) := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hEa.ne', Complex.ofReal_one, one_smul]
    _ = _ := congrArg (_ • ·) he

end

end LinearPMap
