import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Conjugate-linear isometric equivalences
-/

namespace LinearIsometryEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A conjugate-linear isometry conjugates the complex inner product. -/
theorem inner_map_star (e : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    inner ℂ (e x) (e y) = star (inner ℂ x y) := by
  have hI : e (Complex.I • y) = -Complex.I • e y := by
    rw [map_smulₛₗ]
    simp
  have hp : e x + Complex.I • e y = e (x - Complex.I • y) := by simp [map_sub, hI, neg_smul]
  have hm : e x - Complex.I • e y = e (x + Complex.I • y) := by simp [map_add, hI, sub_eq_add_neg, neg_smul]
  apply Complex.ext
  · change RCLike.re (inner ℂ (e x) (e y)) = RCLike.re (inner ℂ x y)
    rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ),
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ)]
    simp only [← map_add, ← map_sub, norm_map]
  · change RCLike.im (inner ℂ (e x) (e y)) = -RCLike.im (inner ℂ x y)
    rw [im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four (𝕜 := ℂ),
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four (𝕜 := ℂ)]
    change (‖e x - Complex.I • e y‖ * ‖e x - Complex.I • e y‖ -
      ‖e x + Complex.I • e y‖ * ‖e x + Complex.I • e y‖) / 4 =
      -((‖x - Complex.I • y‖ * ‖x - Complex.I • y‖ -
        ‖x + Complex.I • y‖ * ‖x + Complex.I • y‖) / 4)
    simp only [hp, hm, norm_map]
    ring

end LinearIsometryEquiv
