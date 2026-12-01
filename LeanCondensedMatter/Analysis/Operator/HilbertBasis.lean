module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

public section

/-!
# Hilbert basis identities and extension

Extend an indexed orthonormal family to a Hilbert basis while retaining an injective
map of the original index type into the basis index type. The squared-coefficient
Parseval identity is expressed directly using Mathlib's `lp.hasSum_norm`.
-/

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An indexed orthonormal family embeds into a Hilbert basis, preserving its vectors. -/
theorem exists_hilbertBasis_extension_injective {d : ι → E} (hd : Orthonormal 𝕜 d) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (e : ι → w),
      Function.Injective e ∧ ∀ i, b (e i) = d i := by
  obtain ⟨w, b, hsub, hb⟩ := hd.toSubtypeRange.exists_hilbertBasis_extension
  let e : ι → w := fun i => ⟨d i, hsub ⟨i, rfl⟩⟩
  refine ⟨w, b, e, ?_, ?_⟩
  · intro i j hij
    exact hd.linearIndependent.injective (congrArg Subtype.val hij)
  · intro i
    rw [hb]

end Orthonormal

namespace HilbertBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Parseval's identity for the squared norms of Hilbert-basis coefficients. -/
theorem hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖inner 𝕜 (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two,
    b.repr_apply_apply, b.repr.norm_map] using (lp.hasSum_norm (p := 2) (by norm_num) (b.repr x))

/-- A summable nonnegative family of weights and uniformly bounded vectors give an
absolutely summable weighted family of squared basis coefficients. -/
theorem summable_weighted_norm_sq_inner {κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (p : κ → ℝ) (hp : Summable p)
    (hn : ∀ i, 0 ≤ p i) (x : κ → E) (C : ℝ) (hC : ∀ i, ‖x i‖ ≤ C) :
    Summable (fun ij : κ × ι => p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2) := by
  have hrow (i : κ) : HasSum (fun j : ι => p i * ‖inner 𝕜 (b j) (x i)‖ ^ 2)
      (p i * ‖x i‖ ^ 2) :=
    (b.hasSum_norm_sq_inner (x i)).mul_left (p i)
  have hs : Summable (fun i => p i * ‖x i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hn i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left
        (by nlinarith [hC i, norm_nonneg (x i),
          mul_nonneg (sub_nonneg.mpr (hC i)) (add_nonneg (norm_nonneg (x i))
            ((norm_nonneg (x i)).trans (hC i)))]) (hn i))
      (hp.mul_right (C ^ 2))
  exact (summable_prod_of_nonneg
    (f := fun ij : κ × ι => p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2)
    (fun ij => mul_nonneg (hn ij.1) (sq_nonneg _))).2
    ⟨fun i => (hrow i).summable, by simpa only [fun i => (hrow i).tsum_eq] using hs⟩

/-- The ordered product of two matrix coefficients is absolutely summable after weighting
by a summable nonnegative family, provided both vector families are uniformly bounded.
No finite-dimensionality or countability of the index is needed. -/
theorem summable_norm_weighted_inner_mul_inner {κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (p : κ → ℝ) (hp : Summable p)
    (hn : ∀ i, 0 ≤ p i) (x y : κ → E) (C D : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ C) (hy : ∀ i, ‖y i‖ ≤ D) :
    Summable (fun ij : κ × ι =>
      ‖(p ij.1 : 𝕜) * inner 𝕜 (x ij.1) (b ij.2) * inner 𝕜 (b ij.2) (y ij.1)‖) := by
  have hs := (b.summable_weighted_norm_sq_inner p hp hn x C hx).add
    (b.summable_weighted_norm_sq_inner p hp hn y D hy)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ij => ?_) hs
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hn ij.1),
    norm_inner_symm (𝕜 := 𝕜) (x ij.1) (b ij.2)]
  change p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ *
      ‖inner 𝕜 (b ij.2) (y ij.1)‖ ≤
    p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2 +
      p ij.1 * ‖inner 𝕜 (b ij.2) (y ij.1)‖ ^ 2
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖inner 𝕜 (b ij.2) (x ij.1)‖ -
      ‖inner 𝕜 (b ij.2) (y ij.1)‖),
      mul_nonneg (norm_nonneg (inner 𝕜 (b ij.2) (x ij.1)))
        (norm_nonneg (inner 𝕜 (b ij.2) (y ij.1)))]) (hn ij.1)

end HilbertBasis
