import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

set_option linter.style.header false

/-!
# Conjugate-linear isometries

Here an antiunitary is a surjective conjugate-linear (antilinear) isometry over ℂ.
A conjugation is an antiunitary involution. Polarization needs neither surjectivity nor `Θ² = 1`.
-/

/-- A conjugate-linear isometry conjugates the inner product, without surjectivity. -/
theorem SemilinearIsometryClass.inner_map_map_eq_star
    {𝕜 H K F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup K] [InnerProductSpace 𝕜 K] [FunLike F H K]
    [SemilinearIsometryClass F (starRingEnd 𝕜) H K] (e : F) (x y : H) :
    inner 𝕜 (e x) (e y) = star (inner 𝕜 x y) := by
  have hre (z : H) : RCLike.re (inner 𝕜 (e x) (e z)) = RCLike.re (inner 𝕜 x z) := by
    simp only [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← map_add, ← map_sub, norm_map]
  rw [RCLike.star_def]
  refine RCLike.ext (by rw [RCLike.conj_re]; exact hre y) ?_
  simpa only [map_smulₛₗ, RCLike.conj_I, inner_smul_right, neg_mul, map_neg,
    RCLike.I_mul_re, neg_neg, RCLike.conj_im] using hre ((RCLike.I : 𝕜) • y)
