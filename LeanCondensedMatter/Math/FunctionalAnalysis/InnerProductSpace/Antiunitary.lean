import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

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

/-- The image of a Hilbert basis under an antiunitary is a Hilbert basis.
Conjugating the coordinates in `ℓ²` makes the transported coordinate map linear. -/
theorem HilbertBasis.exists_mapAntiunitary {𝕜 ι H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (b : HilbertBasis ι 𝕜 H) (e : H ≃ₗᵢ⋆[𝕜] K) :
    ∃ b' : HilbertBasis ι 𝕜 K, ∀ i, b' i = e (b i) := by
  classical
  refine ⟨.ofRepr ((e.symm.trans b.repr).trans (starₗᵢ 𝕜)), fun i => ?_⟩
  rw [← HilbertBasis.repr_symm_single, ← b.repr_symm_single]
  change e (b.repr.symm (star (lp.single 2 i (1 : 𝕜)))) = e (b.repr.symm (lp.single 2 i 1))
  congr 2
  exact lp.ext (funext fun j => by by_cases h : j = i <;> simp [lp.star_apply, lp.single_apply, h])
