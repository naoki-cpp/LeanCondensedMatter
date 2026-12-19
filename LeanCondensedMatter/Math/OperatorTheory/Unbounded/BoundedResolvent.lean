import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.Unitary

set_option linter.style.header false

/-!
# Nonreal resolvents of unbounded self-adjoint operators

For a symmetric partially defined operator on a complex Hilbert space, the nonreal shift is
bounded below by `|im z|` on its domain. For a self-adjoint operator, its graph is closed and
self-adjoint maximality makes the range dense, so the shift is bijective. Its inverse is a
continuous linear map into the operator domain with pointwise norm bound `|im z|⁻¹`.
Composition with the domain inclusion yields the bounded resolvent `R(z) = (z - A)⁻¹`.
The inverse identities give the resolvent identity and pairwise commutation. The adjoint is
the resolvent at the conjugate spectral parameter, and the associated Cayley transform
`1 + (star z - z) • R(z)` is unitary. These results supply the bounded approximation theory
used in the Stone construction.
-/

namespace LinearPMap

noncomputable section

open Complex Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A : H →ₗ.[ℂ] H}

/-- The domain-level linear map `x ↦ z x - A x` associated with a partial operator. -/
def shiftDomainMap (A : H →ₗ.[ℂ] H) (z : ℂ) : A.domain →ₗ[ℂ] H :=
  z • A.domain.subtype - A.toFun

/-- For a symmetric partial operator, the quadratic form `⟪x, A x⟫` is real on the domain. -/
theorem IsFormalAdjoint.im_inner_self_apply_eq_zero
    (hA : A.IsFormalAdjoint A) (x : A.domain) :
    (inner ℂ (x : H) (A x)).im = 0 := by
  have hsymm : inner ℂ (A x) (x : H) = inner ℂ (x : H) (A x) := hA x x
  have himsymm := inner_im_symm (𝕜 := ℂ) (A x) (x : H)
  change
    (inner ℂ (A x) (x : H)).im = -(inner ℂ (x : H) (A x)).im at himsymm
  have heqim := congrArg Complex.im hsymm
  linarith

/-- A symmetric partial operator shifted by `z` is bounded below by `|im z|` on its domain.

This estimate is the elementary resolvent inequality
`|im z| ‖x‖ ≤ ‖A x - z x‖`. It does not require closedness or self-adjoint maximality; symmetry
alone is enough. -/
theorem IsFormalAdjoint.abs_im_mul_norm_le_norm_sub_smul
    (hA : A.IsFormalAdjoint A) (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖A x - z • (x : H)‖ := by
  have hself :
      inner ℂ (x : H) (x : H) = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
    simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x : H)
  have hinner_im :
      (inner ℂ (x : H) (A x - z • (x : H))).im =
        -z.im * ‖(x : H)‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, hself]
    change
      (inner ℂ (x : H) (A x)).im -
          (z * ((‖(x : H)‖ ^ 2 : ℝ) : ℂ)).im =
        -z.im * ‖(x : H)‖ ^ 2
    rw [hA.im_inner_self_apply_eq_zero x]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, zero_sub]
    ring
  have habs :
      |(inner ℂ (x : H) (A x - z • (x : H))).im| =
        |z.im| * ‖(x : H)‖ ^ 2 := by
    rw [hinner_im, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖(x : H)‖)]
  have hcs :
      |z.im| * ‖(x : H)‖ ^ 2 ≤
        ‖(x : H)‖ * ‖A x - z • (x : H)‖ := by
    calc
      |z.im| * ‖(x : H)‖ ^ 2 =
          |(inner ℂ (x : H) (A x - z • (x : H))).im| := habs.symm
      _ ≤ ‖inner ℂ (x : H) (A x - z • (x : H))‖ :=
        Complex.abs_im_le_norm _
      _ ≤ ‖(x : H)‖ * ‖A x - z • (x : H)‖ :=
        norm_inner_le_norm _ _
  by_cases hx : ‖(x : H)‖ = 0
  · simp [hx]
  · have hxpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith [hcs]

/-- A uniform lower norm bound on a shift makes it injective on the domain. -/
theorem shiftDomainMap_injective_of_bound {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : A.domain, c * ‖(x : H)‖ ≤ ‖shiftDomainMap A z x‖) :
    Function.Injective (shiftDomainMap A z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hle := h x
  rw [hx, norm_zero] at hle
  have hzero : ‖(x : H)‖ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg _)
  exact Subtype.ext (norm_eq_zero.mp hzero)

variable [CompleteSpace H]

private theorem formalAdjoint_of_selfAdjoint (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using
    LinearPMap.adjoint_isFormalAdjoint hA.dense_domain


/-- A uniformly bounded-below shift of a self-adjoint operator has closed range.

If `(z - A) xₙ` converges, the shift lower bound makes `xₙ` a Cauchy sequence. Completeness
provides a limit `x`, and the closed graph of the self-adjoint operator recovers `x ∈ D(A)` together
with the limiting value of `A x`. -/
private theorem isSelfAdjoint_shiftDomainMap_range_isClosed
    (hA : IsSelfAdjoint A) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : A.domain, c * ‖(x : H)‖ ≤ ‖shiftDomainMap A z x‖) :
    _root_.IsClosed (Set.range (shiftDomainMap A z)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu huy
  choose x hx using hu
  have huCauchy : CauchySeq u := huy.cauchySeq
  have hxCauchy : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.cauchySeq_iff.mp huCauchy) (c * ε) (mul_pos hc hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hshift : shiftDomainMap A z (x m - x n) = u m - u n := by
      rw [(shiftDomainMap A z).map_sub, hx m, hx n]
    have hbound' :
        c * dist (x m : H) (x n : H) ≤ dist (u m) (u n) := by
      calc
        c * dist (x m : H) (x n : H) =
            c * ‖(((x m - x n : A.domain) : H))‖ := by
              simp only [dist_eq_norm, Submodule.coe_sub]
        _ ≤ ‖shiftDomainMap A z (x m - x n)‖ := hbound _
        _ = dist (u m) (u n) := by
          rw [hshift, dist_eq_norm]
    exact (mul_lt_mul_iff_of_pos_left hc).mp (hbound'.trans_lt (hN m hm n hn))
  obtain ⟨xlim, hxlim⟩ := cauchySeq_tendsto_of_complete hxCauchy
  have hAeq : ∀ n, A (x n) = z • (x n : H) - u n := by
    intro n
    have hn := hx n
    change z • (x n : H) - A (x n) = u n at hn
    rw [← hn]
    abel
  have hAseq : Tendsto (fun n => A (x n)) atTop (𝓝 (z • xlim - y)) := by
    exact ((hxlim.const_smul z).sub huy).congr'
      (Eventually.of_forall fun n => (hAeq n).symm)
  have hpair :
      Tendsto (fun n => ((x n : H), A (x n))) atTop (𝓝 (xlim, z • xlim - y)) :=
    hxlim.prodMk_nhds hAseq
  have hgraph : (xlim, z • xlim - y) ∈ A.graph := by
    apply hA.isClosed.mem_of_tendsto hpair
    exact Eventually.of_forall fun n => (A.mem_graph_iff').2 ⟨x n, rfl⟩
  obtain ⟨xdom, hxdom⟩ := (A.mem_graph_iff').1 hgraph
  have hxdom_val : (xdom : H) = xlim := congrArg Prod.fst hxdom
  have hA_val : A xdom = z • xlim - y := congrArg Prod.snd hxdom
  refine ⟨xdom, ?_⟩
  change z • (xdom : H) - A xdom = y
  rw [hA_val, hxdom_val]
  abel

/-- An injective conjugate shift forces dense range by self-adjointness. -/
private theorem isSelfAdjoint_shiftDomainMap_range_orthogonal_eq_bot
    (hA : IsSelfAdjoint A) {z : ℂ}
    (hconj : Function.Injective (shiftDomainMap A (star z))) :
    (LinearMap.range (shiftDomainMap A z))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  have hzero : ∀ x : A.domain, inner ℂ w (shiftDomainMap A z x) = 0 := by
    intro x
    exact ((LinearMap.range (shiftDomainMap A z)).mem_orthogonal' w).1 hw
      (shiftDomainMap A z x) ⟨x, rfl⟩
  have hrel : ∀ x : A.domain,
      inner ℂ (star z • w) (x : H) = inner ℂ w (A x) := by
    intro x
    have hz0 := hzero x
    change inner ℂ w (z • (x : H) - A x) = 0 at hz0
    rw [inner_sub_right, inner_smul_right] at hz0
    have hzrel : inner ℂ w (A x) = z * inner ℂ w (x : H) := (sub_eq_zero.mp hz0).symm
    calc
      inner ℂ (star z • w) (x : H) = z * inner ℂ w (x : H) := by
        rw [inner_smul_left]
        simp
      _ = inner ℂ w (A x) := hzrel.symm
  have hwadj : w ∈ A.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists w ⟨star z • w, hrel⟩
  have hadj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hwdom : w ∈ A.domain := by
    simpa only [hadj] using hwadj
  let wdom : A.domain := ⟨w, hwdom⟩
  have hformal := formalAdjoint_of_selfAdjoint hA
  have hAw : A wdom = star z • w := by
    apply hA.dense_domain.eq_of_inner_left ℂ
    intro v hv
    let vdom : A.domain := ⟨v, hv⟩
    exact (hformal wdom vdom).trans (hrel vdom).symm
  have hshift : shiftDomainMap A (star z) wdom = 0 := by
    change star z • w - A wdom = 0
    rw [hAw, sub_self]
  have hwzero : wdom = 0 := hconj (hshift.trans ((shiftDomainMap A (star z)).map_zero).symm)
  change w = 0
  simpa [wdom] using congrArg Subtype.val hwzero

/-- A bounded-below shift with injective conjugate shift is bijective on the
domain of a self-adjoint operator. -/
theorem isSelfAdjoint_shiftDomainMap_bijective_of_bound
    (hA : IsSelfAdjoint A) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : A.domain, c * ‖(x : H)‖ ≤ ‖shiftDomainMap A z x‖)
    (hconj : Function.Injective (shiftDomainMap A (star z))) :
    Function.Bijective (shiftDomainMap A z) := by
  refine ⟨shiftDomainMap_injective_of_bound hc hbound, ?_⟩
  rw [← Set.range_eq_univ,
    ← (isSelfAdjoint_shiftDomainMap_range_isClosed hA hc hbound).closure_eq]
  change _root_.closure ((LinearMap.range (shiftDomainMap A z) : Submodule ℂ H) : Set H) = Set.univ
  rw [← Submodule.topologicalClosure_coe,
    (Submodule.topologicalClosure_eq_top_iff).2
      (isSelfAdjoint_shiftDomainMap_range_orthogonal_eq_bot hA hconj)]
  rfl

/-- Every nonreal shift of a self-adjoint operator is bijective on its operator domain. -/
theorem isSelfAdjoint_shiftDomainMap_bijective
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Bijective (shiftDomainMap A z) := by
  have h (w : ℂ) (x : A.domain) :
      |w.im| * ‖(x : H)‖ ≤ ‖shiftDomainMap A w x‖ := by
    change |w.im| * ‖(x : H)‖ ≤ ‖w • (x : H) - A x‖
    rw [norm_sub_rev]
    exact (formalAdjoint_of_selfAdjoint hA).abs_im_mul_norm_le_norm_sub_smul w x
  have hz' : (star z).im ≠ 0 := by simpa using neg_ne_zero.mpr hz
  exact isSelfAdjoint_shiftDomainMap_bijective_of_bound hA (abs_pos.mpr hz) (h z)
    (shiftDomainMap_injective_of_bound (abs_pos.mpr hz') (h (star z)))

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonreal shift of a self-adjoint operator, viewed as a linear equivalence from its domain onto
all of the ambient Hilbert space. -/
noncomputable def nonrealShiftLinearEquiv
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    A.domain ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective (shiftDomainMap A z)
    (isSelfAdjoint_shiftDomainMap_bijective hA hz)

private theorem nonrealShiftLinearEquiv_symm_norm_le
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    ‖(nonrealShiftLinearEquiv A hA z hz).symm y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
  let e := nonrealShiftLinearEquiv A hA z hz
  let x : A.domain := e.symm y
  have hbound := (formalAdjoint_of_selfAdjoint hA).abs_im_mul_norm_le_norm_sub_smul z x
  have hright : shiftDomainMap A z x = y := by
    exact e.apply_symm_apply y
  have hright' : z • (x : H) - A x = y := hright
  rw [norm_sub_rev, hright'] at hbound
  have himpos : 0 < |z.im| := abs_pos.mpr hz
  have hdiv : ‖(x : H)‖ ≤ ‖y‖ / |z.im| := by
    apply (le_div_iff₀ himpos).2
    simpa [mul_comm] using hbound
  simpa [e, x, div_eq_mul_inv, mul_comm] using hdiv

/-- The inverse nonreal shift, bundled as a continuous linear map into the operator domain. -/
noncomputable def nonrealShiftInverseDomain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    H →L[ℂ] A.domain :=
  (nonrealShiftLinearEquiv A hA z hz).symm.toLinearMap.mkContinuous |z.im|⁻¹
    (nonrealShiftLinearEquiv_symm_norm_le A hA z hz)

/-- Applying the shifted operator to its domain-valued bounded inverse gives the identity. -/
theorem shiftDomainMap_nonrealShiftInverseDomain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    shiftDomainMap A z (nonrealShiftInverseDomain A hA z hz y) = y := by
  change nonrealShiftLinearEquiv A hA z hz
      ((nonrealShiftLinearEquiv A hA z hz).symm y) = y
  exact (nonrealShiftLinearEquiv A hA z hz).apply_symm_apply y

/-- The bounded resolvent `(z - A)⁻¹` as an operator on the ambient Hilbert space. -/
noncomputable def nonrealResolvent
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    H →L[ℂ] H :=
  A.domain.subtypeL.comp (nonrealShiftInverseDomain A hA z hz)

@[simp]
theorem nonrealResolvent_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    nonrealResolvent A hA z hz y =
      (nonrealShiftInverseDomain A hA z hz y : H) := by
  rfl

/-- Pointwise norm estimate for the bounded nonreal resolvent. -/
theorem norm_nonrealResolvent_le
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    ‖nonrealResolvent A hA z hz y‖ ≤ |z.im|⁻¹ * ‖y‖ := by
  exact nonrealShiftLinearEquiv_symm_norm_le A hA z hz y

/-- The resolvent value lies in the original unbounded operator domain. -/
theorem nonrealResolvent_mem_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    nonrealResolvent A hA z hz y ∈ A.domain :=
  (nonrealShiftInverseDomain A hA z hz y).property

/-- The resolvent characterizes solutions of the shifted equation on the operator domain. -/
theorem shift_apply_eq_iff_eq_nonrealResolvent
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (x : A.domain) (y : H) :
    z • (x : H) - A x = y ↔ (x : H) = nonrealResolvent A hA z hz y :=
  (nonrealShiftLinearEquiv A hA z hz).eq_symm_apply.symm.trans Subtype.val_inj.symm

/-- The bounded resolvent is a right inverse of the nonreal shift. -/
theorem smul_sub_apply_nonrealResolvent
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    z • nonrealResolvent A hA z hz y -
      A ⟨nonrealResolvent A hA z hz y,
        nonrealResolvent_mem_domain A hA z hz y⟩ = y := by
  exact shiftDomainMap_nonrealShiftInverseDomain A hA z hz y

/-- The bounded resolvent is also a left inverse of the nonreal shift on the original domain. -/
theorem nonrealResolvent_shift_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (x : A.domain) :
    nonrealResolvent A hA z hz (z • (x : H) - A x) = (x : H) := by
  exact ((shift_apply_eq_iff_eq_nonrealResolvent A hA z hz x _).mp rfl).symm

/-- A bounded realization agreeing with a self-adjoint operator on its dense domain is
self-adjoint; this is not an independent assumption on the bounded operator. -/
theorem isSelfAdjoint_of_boundedRealization
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x : A.domain, A x = B (x : H)) : IsSelfAdjoint B := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  refine eqOn_closure₂ (s := (A.domain : Set H)) (t := (A.domain : Set H))
    (f := fun u v => inner ℂ (B u) v) (g := fun u v => inner ℂ u (B v))
    ?_ (by fun_prop) (by fun_prop) x (hA.dense_domain x) y (hA.dense_domain y)
  intro u hu v hv
  simpa only [hB] using formalAdjoint_of_selfAdjoint hA ⟨u, hu⟩ ⟨v, hv⟩

/-- The partial and bounded realizations have the same nonreal resolvent. With the
convention here both are `(z − A)⁻¹`, opposite to Teschl, §2.4, Eq. (2.66). -/
theorem nonrealResolvent_eq_resolvent_of_apply_eq
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x : A.domain, A x = B (x : H))
    (z : ℂ) (hz : z.im ≠ 0) :
    nonrealResolvent A hA z hz = resolvent B z := by
  have hres : z ∈ resolventSet ℂ B := spectrum.notMem_iff.mp
    fun h => hz ((isSelfAdjoint_of_boundedRealization A hA B hB).im_eq_zero_of_mem_spectrum h)
  have hi : (algebraMap ℂ (H →L[ℂ] H) z - B) * nonrealResolvent A hA z hz = 1 := by
    ext x
    rw [Algebra.algebraMap_eq_smul_one]
    change z • nonrealResolvent A hA z hz x - B (nonrealResolvent A hA z hz x) = x
    simpa only [hB] using smul_sub_apply_nonrealResolvent A hA z hz x
  exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hres) hi |>.symm

/-- Resolvents commute with applying the generator on its domain in the expected affine form. -/
theorem nonrealResolvent_apply_operator
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (x : A.domain) :
    nonrealResolvent A hA z hz (A x) =
      z • nonrealResolvent A hA z hz (x : H) - (x : H) := by
  have h := nonrealResolvent_shift_apply A hA z hz x
  rw [(nonrealResolvent A hA z hz).map_sub,
    (nonrealResolvent A hA z hz).map_smul] at h
  simpa only [sub_sub_cancel] using congrArg (z • nonrealResolvent A hA z hz (x : H) - ·) h

/-- Pointwise resolvent identity for the convention `R(z) = (z-A)⁻¹`. -/
theorem nonrealResolvent_sub_nonrealResolvent_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (y : H) :
    nonrealResolvent A hA z hz y - nonrealResolvent A hA w hw y =
      (w - z) • nonrealResolvent A hA z hz (nonrealResolvent A hA w hw y) := by
  let x : A.domain :=
    ⟨nonrealResolvent A hA w hw y, nonrealResolvent_mem_domain A hA w hw y⟩
  have hy : w • (x : H) - A x = y :=
    smul_sub_apply_nonrealResolvent A hA w hw y
  calc
    nonrealResolvent A hA z hz y - nonrealResolvent A hA w hw y =
        nonrealResolvent A hA z hz (w • (x : H) - A x) - (x : H) := by rw [hy]
    _ = (w • nonrealResolvent A hA z hz (x : H) -
          nonrealResolvent A hA z hz (A x)) - (x : H) := by
      rw [(nonrealResolvent A hA z hz).map_sub, (nonrealResolvent A hA z hz).map_smul]
    _ = (w - z) • nonrealResolvent A hA z hz (x : H) := by
      rw [nonrealResolvent_apply_operator A hA z hz x]
      module

/-- Bounded nonreal resolvents of one self-adjoint operator commute pairwise. -/
theorem nonrealResolvent_commute
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    Commute (nonrealResolvent A hA z hz) (nonrealResolvent A hA w hw) := by
  change nonrealResolvent A hA z hz * nonrealResolvent A hA w hw =
    nonrealResolvent A hA w hw * nonrealResolvent A hA z hz
  ext y
  by_cases hzw : z = w
  · subst w
    rfl
  · apply smul_right_injective H (sub_ne_zero.mpr (Ne.symm hzw))
    change (w - z) • nonrealResolvent A hA z hz (nonrealResolvent A hA w hw y) =
      (w - z) • nonrealResolvent A hA w hw (nonrealResolvent A hA z hz y)
    rw [← nonrealResolvent_sub_nonrealResolvent_apply, ← neg_sub z w, neg_smul,
      ← nonrealResolvent_sub_nonrealResolvent_apply, neg_sub]

private theorem star_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : (star z).im ≠ 0 := by
  simpa using neg_ne_zero.mpr hz

/-- The adjoint of a nonreal resolvent is the resolvent at the conjugate spectral parameter. -/
theorem nonrealResolvent_adjoint
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    star (nonrealResolvent A hA z hz) =
      nonrealResolvent A hA (star z) (star_im_ne_zero hz) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff
    (nonrealResolvent A hA (star z) (star_im_ne_zero hz))
    (nonrealResolvent A hA z hz)).2
  intro x y
  let u : A.domain := nonrealShiftInverseDomain A hA (star z) (star_im_ne_zero hz) x
  let v : A.domain := nonrealShiftInverseDomain A hA z hz y
  have hu : star z • (u : H) - A u = x := by
    exact shiftDomainMap_nonrealShiftInverseDomain A hA (star z) (star_im_ne_zero hz) x
  have hv : z • (v : H) - A v = y := by
    exact shiftDomainMap_nonrealShiftInverseDomain A hA z hz y
  change inner ℂ (u : H) y = inner ℂ x (v : H)
  rw [← hu, ← hv, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    (formalAdjoint_of_selfAdjoint hA u v)]
  simp

/-- Cayley transform associated with a nonreal spectral parameter. -/
noncomputable def cayleyTransform
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    H →L[ℂ] H :=
  1 + (star z - z) • nonrealResolvent A hA z hz

/-- The Cayley transform sends `(z-A)u` to `(star z-A)u`. -/
theorem cayleyTransform_shift_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (u : A.domain) :
    cayleyTransform A hA z hz (z • (u : H) - A u) =
      star z • (u : H) - A u := by
  change (z • (u : H) - A u) +
    (star z - z) • nonrealResolvent A hA z hz (z • (u : H) - A u) = _
  rw [nonrealResolvent_shift_apply A hA z hz u]
  module

/-- Conjugating the spectral parameter gives the adjoint Cayley transform. -/
theorem cayleyTransform_adjoint
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    star (cayleyTransform A hA z hz) =
      cayleyTransform A hA (star z) (star_im_ne_zero hz) := by
  simp only [cayleyTransform, star_add, star_one, star_smul,
    nonrealResolvent_adjoint, star_sub, star_star]

/-- The Cayley transforms at `z` and `star z` are mutual inverses in this order. -/
private theorem cayleyTransform_conj_comp
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    cayleyTransform A hA (star z) (star_im_ne_zero hz) *
        cayleyTransform A hA z hz = 1 := by
  ext y
  obtain ⟨u, rfl⟩ := (isSelfAdjoint_shiftDomainMap_bijective hA hz).surjective y
  change cayleyTransform A hA (star z) (star_im_ne_zero hz)
    (cayleyTransform A hA z hz (z • (u : H) - A u)) = z • (u : H) - A u
  rw [cayleyTransform_shift_apply, cayleyTransform_shift_apply, star_star]

/-- The Cayley transform at a nonreal spectral parameter is unitary. -/
theorem cayleyTransform_mem_unitary
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    cayleyTransform A hA z hz ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  rw [cayleyTransform_adjoint]
  exact ⟨cayleyTransform_conj_comp A hA z hz,
    by simpa using cayleyTransform_conj_comp A hA (star z) (star_im_ne_zero hz)⟩

end

end LinearPMap
