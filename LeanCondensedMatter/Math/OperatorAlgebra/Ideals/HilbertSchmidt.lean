import Mathlib.Analysis.Normed.Ring.InfiniteSum
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.Compact
import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option linter.style.header false

/-!
# Hilbert–Schmidt operators: membership, pairing, norm, and compactness

This module defines Hilbert–Schmidt bounded operators on a Hilbert space and proves that
`Σᵢ ‖T dᵢ‖²`, when summable, has the same value for every Hilbert basis `d`. It also proves
closure of the Hilbert–Schmidt property under adjoints and composition with bounded operators.

The basis-independent square-summability condition supports the Hilbert–Schmidt inner product,
the canonical squared norm and its bounded-composition estimates, and the trace pairing
`Tr[S† T]` for Hilbert–Schmidt `S` and `T`, including non-self-adjoint products.
-/

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is Hilbert–Schmidt with respect to a given Hilbert basis `d`: the squared norms of its
images on the basis vectors are summable. Its relation to the basis-independent predicate is
`isHilbertSchmidt_iff_isHilbertSchmidtWrt`. -/
def IsHilbertSchmidtWrt {ι : Type*} (d : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : Prop :=
  Summable (fun i => ‖T (d i)‖ ^ 2)

/-- **`T` is Hilbert–Schmidt**, independently of any particular choice of Hilbert basis. -/
def IsHilbertSchmidt (T : H →L[ℂ] H) : Prop :=
  ∃ (w : Set H) (d : HilbertBasis w ℂ H), IsHilbertSchmidtWrt d T

namespace IsHilbertSchmidt

/-- The basis-independent squared Hilbert--Schmidt norm. -/
noncomputable def normSq {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) : ℝ :=
  let w : Set H := Classical.choose hT
  let hw : ∃ d : HilbertBasis w ℂ H, IsHilbertSchmidtWrt d T :=
    Classical.choose_spec hT
  let d : HilbertBasis w ℂ H := Classical.choose hw
  have _hs : Summable (fun i => ‖T (d i)‖ ^ 2) := Classical.choose_spec hw
  ∑' i, ‖T (d i)‖ ^ 2

/-- The squared Hilbert--Schmidt norm is nonnegative. -/
theorem normSq_nonneg {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) :
    0 ≤ hT.normSq := by
  unfold normSq
  exact tsum_nonneg fun _ => sq_nonneg _

end IsHilbertSchmidt

/-- Pointwise squared-norm bound used by membership and norm estimates. -/
private theorem norm_sq_apply_le_opNorm_sq (B : H →L[ℂ] H) (x : H) :
    ‖B x‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x) 2

/-- Left composition by a bounded operator preserves Hilbert–Schmidt membership, using
the operator-norm bound on each vector in a witnessing Hilbert basis. -/
theorem isHilbertSchmidt_comp_left (B : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (B * T) := by
  obtain ⟨w, d, hd⟩ := hT
  refine ⟨w, d, ?_⟩
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (fun i => by simpa only [mul_apply_eq_comp] using norm_sq_apply_le_opNorm_sq B (T (d i)))
    (hd.mul_left (‖B‖ ^ 2))

variable [CompleteSpace H]

/-- A rank-one operator is Hilbert–Schmidt for arbitrary defining vectors. -/
theorem isHilbertSchmidt_rankOne (x y : H) : IsHilbertSchmidt (InnerProductSpace.rankOne ℂ x y) := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  refine ⟨w, d, ?_⟩
  simpa only [IsHilbertSchmidtWrt, InnerProductSpace.rankOne_apply, norm_smul, mul_pow,
    norm_inner_symm (𝕜 := ℂ) y] using (d.hasSum_norm_sq_inner y).summable.mul_right (‖x‖ ^ 2)

/-- **The core Fubini computation underlying basis-independence of `innerHS`.** For `S`, `T`
Hilbert–Schmidt with respect to a basis `d`, and *any* other basis `f`, the double sum
`Σᵢⱼ ⟪S dᵢ, fⱼ⟫ ⟪fⱼ, T dᵢ⟫` is absolutely summable by Hölder's inequality and can be summed either row-first
(giving `Σᵢ ⟪S dᵢ, T dᵢ⟫`, via the resolution of the identity along `f`) or column-first (giving
`Σⱼ ⟪T† fⱼ, S† fⱼ⟫`, via the resolution of the identity along `d`, after rewriting each factor
with the adjoint). -/
private theorem hasSum_inner_adjoint_apply {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (f : HilbertBasis κ ℂ H) {S T : H →L[ℂ] H} (hSd : IsHilbertSchmidtWrt d S)
    (hTd : IsHilbertSchmidtWrt d T) :
    HasSum (fun j => (inner ℂ (ContinuousLinearMap.adjoint T (f j))
        (ContinuousLinearMap.adjoint S (f j)) : ℂ))
      (∑' i, (inner ℂ (S (d i)) (T (d i)) : ℂ)) := by
  classical
  set g : ι × κ → ℂ :=
    fun p => (inner ℂ (S (d p.1)) (f p.2) : ℂ) * (inner ℂ (f p.2) (T (d p.1)) : ℂ) with hg_def
  have hg_summable : Summable g := by
    obtain ⟨a, hs⟩ := hSd
    obtain ⟨b, ht⟩ := hTd
    have _ha : 0 ≤ a := hs.nonneg fun _ => sq_nonneg _
    have _hb : 0 ≤ b := ht.nonneg fun _ => sq_nonneg _
    have hS := f.hasSum_weighted_norm_sq_inner (fun _ : ι => 1) (fun _ => zero_le_one)
      (fun i => S (d i)) (by simpa only [one_mul] using hs)
    have hT := f.hasSum_weighted_norm_sq_inner (fun _ : ι => 1) (fun _ => zero_le_one)
      (fun i => T (d i)) (by simpa only [one_mul] using ht)
    simp only [one_mul] at hS hT
    have h := summable_norm_inner_and_tsum_le_of_hasSum_norm_sq (𝕜 := ℂ) hS hT
    simpa only [hg_def, RCLike.inner_apply, inner_conj_symm, mul_comm] using
      Summable.of_norm h.1
  -- Row sums of `g`: the resolution of the identity along `f`, applied to `⟪S dᵢ, T dᵢ⟫`.
  have hrow : ∀ i, HasSum (fun j => g (i, j)) ((inner ℂ (S (d i)) (T (d i)) : ℂ)) := fun i =>
    f.hasSum_inner_mul_inner (S (d i)) (T (d i))
  -- Column sums of `g`: rewrite via the adjoint, then the resolution of the identity along `d`.
  have hcol : ∀ j, HasSum (fun i => g (i, j))
      ((inner ℂ (ContinuousLinearMap.adjoint T (f j)) (ContinuousLinearMap.adjoint S (f j)) :
        ℂ)) := fun j => by
    simpa only [hg_def, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, mul_comm] using
      d.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint T (f j))
        (ContinuousLinearMap.adjoint S (f j))
  have hcolSum := ((Equiv.prodComm κ ι).hasSum_iff.mpr hg_summable.hasSum).prod_fiberwise hcol
  rwa [← (hg_summable.hasSum.prod_fiberwise hrow).tsum_eq] at hcolSum

/-- The squared-norm adjoint identity is the diagonal specialization of the mixed
Hilbert–Schmidt pairing identity, transported from complex to real sums. -/
theorem hasSum_norm_sq_adjoint_apply {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (f : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) {a : ℝ}
    (hd : HasSum (fun i => ‖T (d i)‖ ^ 2) a) :
    HasSum (fun j => ‖(star T) (f j)‖ ^ 2) a := by
  have hself (x : H) : (inner ℂ x x : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    exact (inner_self_eq_norm_sq_to_K x).trans (Complex.ofReal_pow _ _).symm
  have hdiag : HasSum (fun i => (inner ℂ (T (d i)) (T (d i)) : ℂ)) (a : ℂ) := by
    simp_rw [hself]
    exact Complex.hasSum_ofReal.mpr hd
  have h := hasSum_inner_adjoint_apply d f (S := T) (T := T) hd.summable hd.summable
  rw [hdiag.tsum_eq] at h
  simp_rw [hself] at h
  exact Complex.hasSum_ofReal.mp h

/-- **The same basis-independence, phrased for `T` itself rather than its adjoint.** Applying
`hasSum_norm_sq_adjoint_apply` twice — once for `T`, once for `T†` — and using
`T†† = T` transports the sum of squared norms of `T` from any one basis to any other. This
value-level result underlies the canonical basis-independent characterization below. -/
private theorem hasSum_norm_sq_apply_of_hasSum {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (f : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) {a : ℝ}
    (hd : HasSum (fun i => ‖T (d i)‖ ^ 2) a) :
    HasSum (fun j => ‖T (f j)‖ ^ 2) a := by
  simpa only [star_star] using
    hasSum_norm_sq_adjoint_apply f f (star T)
      (hasSum_norm_sq_adjoint_apply d f T hd)

theorem isHilbertSchmidt_iff_isHilbertSchmidtWrt {ι : Type*} (d : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) : IsHilbertSchmidt T ↔ IsHilbertSchmidtWrt d T := by
  constructor
  · rintro ⟨ι', d', hd'⟩
    exact (hasSum_norm_sq_apply_of_hasSum d' d T hd'.hasSum).summable
  · intro hd
    obtain ⟨w, e, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    exact ⟨w, e, (hasSum_norm_sq_apply_of_hasSum d e T hd.hasSum).summable⟩

namespace IsHilbertSchmidt

/-- The square-norm family in every Hilbert basis sums to the canonical Hilbert--Schmidt norm
square. -/
theorem hasSum_norm_sq_apply {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T)
    {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => ‖T (d i)‖ ^ 2) hT.normSq := by
  unfold normSq
  exact hasSum_norm_sq_apply_of_hasSum _ d T ((isHilbertSchmidt_iff_isHilbertSchmidtWrt _ T).mp hT).hasSum

end IsHilbertSchmidt

/-- **Hilbert–Schmidt-ness is preserved by taking the adjoint.** A direct consequence of the
basis-independence computation: `T` being Hilbert–Schmidt with respect to `d` already gives that
`T†` is Hilbert–Schmidt with respect to that *same* `d` (no basis change needed for this
direction). -/
theorem isHilbertSchmidt_adjoint {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (star T) := by
  obtain ⟨w, d, hd⟩ := hT
  exact ⟨w, d, (hasSum_norm_sq_adjoint_apply d d T hd.hasSum).summable⟩

/-- **Composing a Hilbert–Schmidt operator with a bounded operator on the right stays
Hilbert–Schmidt.** Reduced to the left-composition case via the adjoint identity
`(T * B)† = B† * T†`: `T†` is Hilbert–Schmidt (`isHilbertSchmidt_adjoint`), so `B† * T†` is
Hilbert–Schmidt (`isHilbertSchmidt_comp_left`), so its adjoint `T * B` is Hilbert–Schmidt
(`isHilbertSchmidt_adjoint` again, using `T†† = T`). -/
theorem isHilbertSchmidt_comp_right {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T)
    (B : H →L[ℂ] H) : IsHilbertSchmidt (T * B) := by
  simpa only [star_mul, star_star] using
    (isHilbertSchmidt_adjoint (isHilbertSchmidt_comp_left (star B) (isHilbertSchmidt_adjoint hT)))

end ContinuousLinearMap

/-! ## Hilbert–Schmidt inner product -/

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The Hilbert–Schmidt inner product, for a fixed basis.** `Σᵢ ⟪S dᵢ, T dᵢ⟫`.
Convergence for basis-independent Hilbert--Schmidt operators is exposed by
`summable_norm_inner_and_tsum_le_of_hasSum_norm_sq`, and independence of the choice of `d` is
`innerHS_eq_of_isHilbertSchmidt`. -/
noncomputable def innerHS {ι : Type*} (d : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) : ℂ :=
  have _hs : Summable (fun i => inner ℂ (S (d i)) (T (d i))) :=
    Summable.of_norm (summable_norm_inner_and_tsum_le_of_hasSum_norm_sq (𝕜 := ℂ)
      (hS.hasSum_norm_sq_apply d) (hT.hasSum_norm_sq_apply d)).1
  ∑' i, (inner ℂ (S (d i)) (T (d i)) : ℂ)

/-- Taking adjoints reverses the Hilbert–Schmidt pairing, even across different bases. -/
private theorem innerHS_eq_adjoint {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (f : HilbertBasis κ ℂ H) {S T : H →L[ℂ] H} (hS : IsHilbertSchmidt S)
    (hT : IsHilbertSchmidt T) : innerHS d hS hT =
      innerHS f (isHilbertSchmidt_adjoint hT) (isHilbertSchmidt_adjoint hS) :=
  (hasSum_inner_adjoint_apply d f (hS.hasSum_norm_sq_apply d).summable
    (hT.hasSum_norm_sq_apply d).summable).tsum_eq.symm

/-- The Hilbert–Schmidt pairing is independent of the choice of Hilbert basis. -/
theorem innerHS_eq_of_isHilbertSchmidt {ι κ : Type*} (d : HilbertBasis ι ℂ H)
    (f : HilbertBasis κ ℂ H) {S T : H →L[ℂ] H} (hS : IsHilbertSchmidt S)
    (hT : IsHilbertSchmidt T) : innerHS d hS hT = innerHS f hS hT :=
  (innerHS_eq_adjoint d d hS hT).trans (innerHS_eq_adjoint f d hS hT).symm

/-- Right composition can be transferred between the two Hilbert--Schmidt factors by taking the
adjoint:
`⟪S, T W⟫_{HS} = ⟪S W†, T⟫_{HS}`. -/
theorem innerHS_comp_right {ι : Type*} (d : HilbertBasis ι ℂ H)
    {S T : H →L[ℂ] H} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T)
    (W : H →L[ℂ] H) :
    innerHS d hS (isHilbertSchmidt_comp_right hT W) =
      innerHS d (isHilbertSchmidt_comp_right hS (star W)) hT := by
  rw [innerHS_eq_adjoint d d hS (isHilbertSchmidt_comp_right hT W),
    innerHS_eq_adjoint d d (isHilbertSchmidt_comp_right hS (star W)) hT]
  unfold innerHS
  dsimp only
  rw [star_mul, star_mul, star_star]
  exact tsum_congr fun i => adjoint_inner_left W (star S (d i)) (star T (d i))

end ContinuousLinearMap

/-! ## Squared Hilbert–Schmidt norm -/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsHilbertSchmidt

/-- The squared Hilbert--Schmidt norm is strictly positive for a nonzero operator. -/
theorem normSq_pos {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) (hne : T ≠ 0) :
    0 < hT.normSq := by
  refine lt_of_le_of_ne hT.normSq_nonneg fun hz => hne ?_
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  refine b.ext_continuousLinearMap fun i => ?_
  have hs := hT.hasSum_norm_sq_apply b
  have hi := hs.summable.le_tsum i (fun j _ => sq_nonneg ‖T (b j)‖)
  rw [hs.tsum_eq, ← hz] at hi
  simpa using le_antisymm hi (sq_nonneg ‖T (b i)‖)

/-- Taking the adjoint preserves the squared Hilbert--Schmidt norm. -/
theorem normSq_adjoint {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) :
    (isHilbertSchmidt_adjoint hT).normSq = hT.normSq := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  exact ((isHilbertSchmidt_adjoint hT).hasSum_norm_sq_apply d).unique
    (hasSum_norm_sq_adjoint_apply d d T (hT.hasSum_norm_sq_apply d))

/-- Left composition by a bounded operator increases the squared Hilbert--Schmidt norm by at most
the square of the operator norm. -/
theorem normSq_comp_left_le (hT : IsHilbertSchmidt T) (B : H →L[ℂ] H) :
    (isHilbertSchmidt_comp_left B hT).normSq ≤ ‖B‖ ^ 2 * hT.normSq := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  exact hasSum_le
    (fun i => by simpa only [mul_apply_eq_comp] using norm_sq_apply_le_opNorm_sq B (T (d i)))
    ((isHilbertSchmidt_comp_left B hT).hasSum_norm_sq_apply d)
    ((hT.hasSum_norm_sq_apply d).mul_left (‖B‖ ^ 2))

/-- Right composition by a bounded operator increases the squared Hilbert--Schmidt norm by at most
the square of the operator norm. -/
theorem normSq_comp_right_le (hT : IsHilbertSchmidt T) (B : H →L[ℂ] H) :
    (isHilbertSchmidt_comp_right hT B).normSq ≤ ‖B‖ ^ 2 * hT.normSq := by
  rw [← (isHilbertSchmidt_comp_right hT B).normSq_adjoint]
  simpa only [star_mul, hT.normSq_adjoint, norm_star] using
    (isHilbertSchmidt_adjoint hT).normSq_comp_left_le (star B)

/-- Right composition by a contraction does not increase the squared Hilbert--Schmidt norm. -/
theorem normSq_comp_right_le_of_norm_le_one (hT : IsHilbertSchmidt T)
    (B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) :
    (isHilbertSchmidt_comp_right hT B).normSq ≤ hT.normSq := by
  refine (hT.normSq_comp_right_le B).trans ?_
  simpa only [one_pow, one_mul] using
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg B) hB 2) hT.normSq_nonneg

end IsHilbertSchmidt

end ContinuousLinearMap

/-!
## Compactness of Hilbert--Schmidt operators

Hilbert--Schmidt operators are compact. The proof approximates an operator in operator norm by
finite sums of rank-one operators obtained from a Hilbert basis.
-/

noncomputable section

open Filter Topology

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsHilbertSchmidt

private noncomputable def finiteRangeApprox {ι : Type*} (d : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℂ (d i) ((ContinuousLinearMap.adjoint T) (d i))

private theorem norm_sub_finiteRangeApprox_le {ι : Type*} (d : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hd : Summable (fun i => ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2))
    (s : Finset ι) :
    ‖T - finiteRangeApprox d T s‖ ≤
      Real.sqrt (∑' i : {j // j ∉ s}, ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2) := by
  classical
  let tail : ℝ := ∑' i : {j // j ∉ s}, ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2
  have htail_nonneg : 0 ≤ tail := tsum_nonneg fun _ => sq_nonneg _
  refine (T - finiteRangeApprox d T s).opNorm_le_bound (Real.sqrt_nonneg tail) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg tail) (norm_nonneg x)),
    mul_pow, Real.sq_sqrt htail_nonneg]
  let y := (T - finiteRangeApprox d T s) x
  change ‖y‖ ^ 2 ≤ tail * ‖x‖ ^ 2
  have hentry (i : ι) : inner ℂ (d i) y =
      if i ∈ s then 0 else inner ℂ ((ContinuousLinearMap.adjoint T) (d i)) x := by
    by_cases hi : i ∈ s <;>
      simp [y, sub_apply, inner_sub_right, finiteRangeApprox, InnerProductSpace.rankOne_apply,
        inner_sum, inner_smul_right, orthonormal_iff_ite.mp d.orthonormal,
        ContinuousLinearMap.adjoint_inner_left, hi]
  have hzero : ∑ i ∈ s, ‖(inner ℂ (d i) y : ℂ)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hentry, ite_eq_left hi, norm_zero, zero_pow (by decide)]
  have htail := s.hasSum_iff_compl.mp (d.hasSum_norm_sq_inner y)
  rw [hzero, sub_zero] at htail
  have hbound (i : {j // j ∉ s}) :
      ‖(inner ℂ (d i) y : ℂ)‖ ^ 2 ≤
        ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [hentry, ite_eq_right i.2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  exact hasSum_le hbound htail ((hd.subtype (fun j => j ∉ s)).hasSum.mul_right (‖x‖ ^ 2))

/-- Every Hilbert--Schmidt operator is compact. -/
theorem isCompact {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) :
    IsCompactOperator T := by
  classical
  obtain ⟨ι, d, hd⟩ := isHilbertSchmidt_adjoint hT
  let tail : Finset ι → ℝ := fun s =>
    ∑' i : {j // j ∉ s}, ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2
  have htail : Tendsto tail atTop (𝓝 0) := by
    simpa [tail] using
      (tendsto_tsum_compl_atTop_zero
        (fun i : ι => ‖(ContinuousLinearMap.adjoint T) (d i)‖ ^ 2))
  have happ : Tendsto (finiteRangeApprox d T) atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun s => norm_nonneg _)
      (fun s => ?_) (by simpa using htail.sqrt)
    simpa [norm_sub_rev, tail] using norm_sub_finiteRangeApprox_le d hd s
  apply isCompactOperator_of_tendsto happ
  apply Filter.Eventually.of_forall
  intro s
  change finiteRangeApprox d T s ∈ compactOperator (RingHom.id ℂ) H H
  exact Submodule.sum_mem _ fun i _ =>
    InnerProductSpace.isCompactOperator_rankOne (d i) ((ContinuousLinearMap.adjoint T) (d i))

end IsHilbertSchmidt

end ContinuousLinearMap
