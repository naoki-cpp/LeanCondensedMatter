module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

public section

/-!
# Hilbert bases and inner-product series

Absolute summability and Cauchy–Schwarz bounds for arbitrary square-summable vector families,
Hilbert-basis extension of orthonormal families, Parseval identities and weighted coefficient
summability, finite-basis product coefficients, identity resolutions and basis extensionality.
The initial series estimate does not require a Hilbert basis or completeness.
-/

section Series

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The absolute inner-product series of two square-summable vector families is summable
and bounded by the product of their square-sum roots. -/
theorem summable_norm_inner_and_tsum_le_of_hasSum_norm_sq
    {x y : ι → E} {a b : ℝ}
    (hx : HasSum (fun i => ‖x i‖ ^ 2) a) (hy : HasSum (fun i => ‖y i‖ ^ 2) b) :
    Summable (fun i => ‖inner 𝕜 (x i) (y i)‖) ∧
      ∑' i, ‖inner 𝕜 (x i) (y i)‖ ≤ Real.sqrt a * Real.sqrt b := by
  have _ha : 0 ≤ a := hx.nonneg fun _ => sq_nonneg _
  have _hb : 0 ≤ b := hy.nonneg fun _ => sq_nonneg _
  have hxs := hx.summable
  have hys := hy.summable
  obtain ⟨hsum, hC⟩ :=
    Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
      (f := fun i => ‖x i‖) (g := fun i => ‖y i‖)
      (by rw [Real.holderConjugate_iff]; norm_num)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by simpa only [Real.rpow_two] using hxs)
      (by simpa only [Real.rpow_two] using hys)
  have hle (i : ι) : ‖inner 𝕜 (x i) (y i)‖ ≤ ‖x i‖ * ‖y i‖ :=
    norm_inner_le_norm (𝕜 := 𝕜) (x i) (y i)
  have hinner : Summable (fun i => ‖inner 𝕜 (x i) (y i)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hle hsum
  refine ⟨hinner, (hinner.tsum_le_tsum hle hsum).trans ?_⟩
  simpa only [Real.rpow_two, hx.tsum_eq, hy.tsum_eq, ← Real.sqrt_eq_rpow] using hC

end Series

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

open scoped BigOperators

/-- The matrix coefficient of a product in a finite orthonormal basis. -/
theorem OrthonormalBasis.inner_clm_mul_eq_sum
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : OrthonormalBasis ι ℂ H) (S T : H →L[ℂ] H) (i j : ι) :
    inner ℂ (b i) ((S * T) (b j)) =
      ∑ n, inner ℂ (b i) (S (b n)) * inner ℂ (b n) (T (b j)) := by
  have h := b.sum_inner_mul_inner (S.adjoint (b i)) (T (b j))
  simpa only [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using h.symm

/-- The rank-one projections of a finite orthonormal basis form a resolution of the identity. -/
theorem OrthonormalBasis.completeOrthogonalIdempotents_rankOne
    {𝕜 ι H : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (b : OrthonormalBasis ι 𝕜 H) :
    CompleteOrthogonalIdempotents (fun i => InnerProductSpace.rankOne 𝕜 (b i) (b i)) := by
  classical
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, b.sum_rankOne_eq_id⟩
  intro i j hij
  simp only [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
    b.inner_eq_ite, ite_eq_right hij, zero_smul]

/-- In dimension equal to the number of nonzero mutually orthogonal self-adjoint
projections, each projection has rank one. The basis keeps the projection labels. -/
theorem OrthogonalIdempotents.exists_orthonormalBasis_rankOne
    {𝕜 ι H : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] [CompleteSpace H] {P : ι → H →L[𝕜] H}
    (hP : OrthogonalIdempotents P) (hself : ∀ i, IsSelfAdjoint (P i))
    (hne : ∀ i, P i ≠ 0) (hcard : Fintype.card ι = Module.finrank 𝕜 H) :
    ∃ b : OrthonormalBasis ι 𝕜 H, ∀ i, P i = InnerProductSpace.rankOne 𝕜 (b i) (b i) := by
  classical
  have unit (i : ι) : ∃ x : H, ‖x‖ = 1 ∧ P i x = x := by
    obtain ⟨x, hx⟩ : ∃ x : H, P i x ≠ 0 := by
      by_contra! h
      exact hne i (ContinuousLinearMap.ext h)
    have _hn : (‖P i x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
    refine ⟨(‖P i x‖ : 𝕜)⁻¹ • P i x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [map_smul]
      exact congrArg (fun T : H →L[𝕜] H => (‖P i x‖ : 𝕜)⁻¹ • T x) (hP.idem i).eq
  let u i := (unit i).choose
  have hfix (i : ι) : P i (u i) = u i := (unit i).choose_spec.2
  have kill {i j : ι} (h : i ≠ j) : P i (u j) = 0 := by
    rw [← hfix j]
    exact congrArg (fun T : H →L[𝕜] H => T (u j)) (hP.ortho h)
  have ho : Orthonormal 𝕜 u := by
    refine ⟨fun i => (unit i).choose_spec.1, ?_⟩
    intro i j hij
    calc
      inner 𝕜 (u i) (u j) = inner 𝕜 (P i (u i)) (u j) := by rw [hfix]
      _ = inner 𝕜 (u i) (P i (u j)) := (hself i).isSymmetric _ _
      _ = 0 := by rw [kill hij, inner_zero_right]
  let b := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ⇑b = u := OrthonormalBasis.coe_mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  refine ⟨b, fun i => ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  change P i (b j) = InnerProductSpace.rankOne 𝕜 (b i) (b i) (b j)
  rw [InnerProductSpace.rankOne_apply, b.inner_eq_ite, hb]
  by_cases hij : i = j
  · subst j; simp [hfix]
  · rw [ite_eq_right hij, zero_smul, kill hij]

namespace HilbertBasis

/-- Bounded linear maps are determined by their values on a Hilbert basis.
The span need only be dense; no finite basis or completeness of the target is required.
Cf. [Teschl, Problem 1.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=55). -/
theorem ext_continuousLinearMap {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (b : HilbertBasis ι 𝕜 E) {S T : E →L[𝕜] F} (h : ∀ i, S (b i) = T (b i)) : S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    (fun _ ⟨i, hi⟩ => hi ▸ h i)

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Parseval's identity for the squared norms of Hilbert-basis coefficients. -/
theorem hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖inner 𝕜 (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two,
    b.repr_apply_apply, b.repr.norm_map] using (lp.hasSum_norm (p := 2) (by norm_num) (b.repr x))

/-- Weighted Parseval for an arbitrary vector family, with the total sum preserved. -/
theorem hasSum_weighted_norm_sq_inner {κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (p : κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (x : κ → E) {a : ℝ} (hx : HasSum (fun i => p i * ‖x i‖ ^ 2) a) :
    HasSum (fun ij : κ × ι => p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2) a := by
  have hrow (i : κ) : HasSum (fun j : ι => p i * ‖inner 𝕜 (b j) (x i)‖ ^ 2)
      (p i * ‖x i‖ ^ 2) :=
    (b.hasSum_norm_sq_inner (x i)).mul_left (p i)
  have hs := (summable_prod_of_nonneg
    (f := fun ij : κ × ι => p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2)
    (fun ij => mul_nonneg (hn ij.1) (sq_nonneg _))).2
    ⟨fun i => (hrow i).summable, by simpa only [fun i => (hrow i).tsum_eq] using hx.summable⟩
  rw [← (hs.hasSum.prod_fiberwise hrow).unique hx]
  exact hs.hasSum

/-- A summable nonnegative family of weights and uniformly bounded vectors give an
absolutely summable weighted family of squared basis coefficients. -/
theorem summable_weighted_norm_sq_inner {κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (p : κ → ℝ) (hp : Summable p)
    (hn : ∀ i, 0 ≤ p i) (x : κ → E) (C : ℝ) (hC : ∀ i, ‖x i‖ ≤ C) :
    Summable (fun ij : κ × ι => p ij.1 * ‖inner 𝕜 (b ij.2) (x ij.1)‖ ^ 2) := by
  have hs : Summable (fun i => p i * ‖x i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hn i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (hn i))
      (hp.mul_right (C ^ 2))
  exact (b.hasSum_weighted_norm_sq_inner p hn x hs.hasSum).summable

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
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by
      nlinarith [sq_nonneg (‖inner 𝕜 (b ij.2) (x ij.1)‖ -
        ‖inner 𝕜 (b ij.2) (y ij.1)‖),
        sq_nonneg ‖inner 𝕜 (b ij.2) (x ij.1)‖,
        sq_nonneg ‖inner 𝕜 (b ij.2) (y ij.1)‖]) (hn ij.1)

/-- The image of a Hilbert basis under an antiunitary is a Hilbert basis.
Conjugating the coordinates in `ℓ²` makes the transported coordinate map linear. -/
theorem exists_mapAntiunitary {𝕜 ι H K : Type*} [RCLike 𝕜]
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

end HilbertBasis
