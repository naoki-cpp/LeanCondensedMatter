import Mathlib.Analysis.InnerProductSpace.LinearPMap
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

variable [CompleteSpace H]

/-- Self-adjoint specialization of the nonreal-shift lower bound. -/
private theorem isSelfAdjoint_abs_im_mul_norm_le_norm_sub_smul
    (hA : IsSelfAdjoint A) (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖A x - z • (x : H)‖ := by
  have hadj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hformal : A.IsFormalAdjoint A := by
    simpa only [hadj] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  exact hformal.abs_im_mul_norm_le_norm_sub_smul z x

/-- A nonreal shift of a self-adjoint operator has trivial kernel on its domain. -/
private theorem isSelfAdjoint_sub_smul_eq_zero_iff
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) (x : A.domain) :
    A x - z • (x : H) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hbound := isSelfAdjoint_abs_im_mul_norm_le_norm_sub_smul hA z x
    rw [hx, norm_zero] at hbound
    have himpos : 0 < |z.im| := abs_pos.mpr hz
    have hnorm : ‖(x : H)‖ = 0 := by nlinarith [norm_nonneg (x : H)]
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp

/-- The domain-level nonreal shift of a self-adjoint operator is injective. -/
private theorem isSelfAdjoint_shiftDomainMap_injective
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Injective (shiftDomainMap A z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply (isSelfAdjoint_sub_smul_eq_zero_iff hA hz x).mp
  change z • (x : H) - A x = 0 at hx
  exact sub_eq_zero.mpr (sub_eq_zero.mp hx).symm

/-- The range of a nonreal shift of a self-adjoint operator is closed.

If `(z - A) xₙ` converges, the nonreal-shift lower bound makes `xₙ` a Cauchy sequence. Completeness
provides a limit `x`, and the closed graph of the self-adjoint operator recovers `x ∈ D(A)` together
with the limiting value of `A x`. -/
private theorem isSelfAdjoint_shiftDomainMap_range_isClosed
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    _root_.IsClosed (Set.range (shiftDomainMap A z)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu huy
  choose x hx using hu
  have huCauchy : CauchySeq u := huy.cauchySeq
  have himpos : 0 < |z.im| := abs_pos.mpr hz
  have hxCauchy : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.cauchySeq_iff.mp huCauchy) (|z.im| * ε) (mul_pos himpos hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hbound :=
      isSelfAdjoint_abs_im_mul_norm_le_norm_sub_smul hA z (x m - x n)
    have hshift : shiftDomainMap A z (x m - x n) = u m - u n := by
      rw [(shiftDomainMap A z).map_sub, hx m, hx n]
    have hbound' :
        |z.im| * dist (x m : H) (x n : H) ≤ dist (u m) (u n) := by
      calc
        |z.im| * dist (x m : H) (x n : H) =
            |z.im| * ‖(((x m - x n : A.domain) : H))‖ := by
              simp only [dist_eq_norm, Submodule.coe_sub]
        _ ≤ ‖shiftDomainMap A z (x m - x n)‖ := by
          change |z.im| * ‖(((x m - x n : A.domain) : H))‖ ≤ ‖z • (((x m - x n : A.domain) : H)) - A (x m - x n)‖
          rwa [norm_sub_rev]
        _ = dist (u m) (u n) := by
          rw [hshift, dist_eq_norm]
    have hlt :
        |z.im| * dist (x m : H) (x n : H) < |z.im| * ε :=
      lt_of_le_of_lt hbound' (hN m hm n hn)
    nlinarith [hlt]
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

/-- The orthogonal complement of the range of a nonreal self-adjoint shift is trivial. -/
private theorem isSelfAdjoint_shiftDomainMap_range_orthogonal_eq_bot
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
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
  have hformal : A.IsFormalAdjoint A := by
    simpa only [hadj] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hAw : A wdom = star z • w := by
    apply hA.dense_domain.eq_of_inner_left ℂ
    intro v hv
    let vdom : A.domain := ⟨v, hv⟩
    exact (hformal wdom vdom).trans (hrel vdom).symm
  have hshift : A wdom - star z • (wdom : H) = 0 := by
    simpa [wdom] using sub_eq_zero.mpr hAw
  have hzstar : (star z).im ≠ 0 := by
    simpa using neg_ne_zero.mpr hz
  have hwzero : wdom = 0 :=
    (isSelfAdjoint_sub_smul_eq_zero_iff hA hzstar wdom).mp hshift
  change w = 0
  simpa [wdom] using congrArg Subtype.val hwzero

/-- Every nonreal shift of a self-adjoint operator is bijective on its operator domain. -/
theorem isSelfAdjoint_shiftDomainMap_bijective
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Bijective (shiftDomainMap A z) := by
  refine ⟨isSelfAdjoint_shiftDomainMap_injective hA hz, ?_⟩
  rw [← Set.range_eq_univ, ← (isSelfAdjoint_shiftDomainMap_range_isClosed hA hz).closure_eq]
  change _root_.closure ((LinearMap.range (shiftDomainMap A z) : Submodule ℂ H) : Set H) = Set.univ
  rw [← Submodule.topologicalClosure_coe,
    (Submodule.topologicalClosure_eq_top_iff).2
      (isSelfAdjoint_shiftDomainMap_range_orthogonal_eq_bot hA hz)]
  rfl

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
  have hbound := isSelfAdjoint_abs_im_mul_norm_le_norm_sub_smul hA z x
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
  exact congrArg Subtype.val ((nonrealShiftLinearEquiv A hA z hz).symm_apply_apply x)

/-- The bounded resolvent is injective even when the original generator is unbounded. -/
theorem nonrealResolvent_injective
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    Function.Injective (nonrealResolvent A hA z hz) := by
  intro x y hxy
  apply (nonrealShiftLinearEquiv A hA z hz).symm.injective
  apply Subtype.ext
  exact hxy

/-- The range of a nonreal resolvent is exactly the unbounded generator domain. -/
theorem nonrealResolvent_range
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    LinearMap.range (nonrealResolvent A hA z hz).toLinearMap = A.domain := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact nonrealResolvent_mem_domain A hA z hz y
  · intro x hx
    let u : A.domain := ⟨x, hx⟩
    exact ⟨z • x - A u, nonrealResolvent_shift_apply A hA z hz u⟩

/-- The partial-operator and Banach-algebra resolvents agree whenever the partial operator acts as the bounded operator on its domain.
The domain need not be assumed to be the entire space. -/
theorem nonrealResolvent_eq_resolvent_of_apply_eq
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : ∀ x : A.domain, A x = B (x : H))
    (z : ℂ) (hz : z.im ≠ 0) (hres : z ∈ resolventSet ℂ B) :
    nonrealResolvent A hA z hz = resolvent B z := by
  ext x
  let y : A.domain := ⟨nonrealResolvent A hA z hz x,
    nonrealResolvent_mem_domain A hA z hz x⟩
  have hy : z • (y : H) - A y = x :=
    smul_sub_apply_nonrealResolvent A hA z hz x
  have hinv : resolvent B z * (algebraMap ℂ (H →L[ℂ] H) z - B) = 1 := by
    rw [spectrum.resolvent_eq hres]
    exact hres.val_inv_mul
  have hshift : (algebraMap ℂ (H →L[ℂ] H) z - B) (y : H) = x := by
    rw [Algebra.algebraMap_eq_smul_one]
    change z • (y : H) - B (y : H) = x
    rw [← hB y, hy]
  have he := congrArg (fun T : H →L[ℂ] H => T (y : H)) hinv
  change resolvent B z ((algebraMap ℂ (H →L[ℂ] H) z - B) (y : H)) = (y : H) at he
  rw [hshift] at he
  exact he.symm

/-- Resolvents commute with applying the generator on its domain in the expected affine form. -/
theorem nonrealResolvent_apply_operator
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (x : A.domain) :
    nonrealResolvent A hA z hz (A x) =
      z • nonrealResolvent A hA z hz (x : H) - (x : H) := by
  have h := nonrealResolvent_shift_apply A hA z hz x
  rw [(nonrealResolvent A hA z hz).map_sub,
    (nonrealResolvent A hA z hz).map_smul] at h
  calc
    nonrealResolvent A hA z hz (A x) =
        z • nonrealResolvent A hA z hz (x : H) -
          (z • nonrealResolvent A hA z hz (x : H) - nonrealResolvent A hA z hz (A x)) := by abel
    _ = _ := by rw [h]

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
  · have h₁ := nonrealResolvent_sub_nonrealResolvent_apply A hA z w hz hw y
    have h₂ := nonrealResolvent_sub_nonrealResolvent_apply A hA w z hw hz y
    have hscaled :
        (w - z) • nonrealResolvent A hA z hz (nonrealResolvent A hA w hw y) =
          (w - z) • nonrealResolvent A hA w hw (nonrealResolvent A hA z hz y) := by
      calc
        (w - z) • nonrealResolvent A hA z hz (nonrealResolvent A hA w hw y) =
            nonrealResolvent A hA z hz y - nonrealResolvent A hA w hw y := h₁.symm
        _ = -(nonrealResolvent A hA w hw y - nonrealResolvent A hA z hz y) := by
          module
        _ = -((z - w) • nonrealResolvent A hA w hw
              (nonrealResolvent A hA z hz y)) := by rw [h₂]
        _ = (w - z) • nonrealResolvent A hA w hw
              (nonrealResolvent A hA z hz y) := by
          module
    have hne : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
    have hcancel := congrArg (fun v : H => (w - z)⁻¹ • v) hscaled
    simpa [smul_smul, hne] using hcancel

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
  have hAu : A u = star z • (u : H) - x := by
    rw [← hu]
    abel
  have hformal : A.IsFormalAdjoint A := by
    have hadj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
    simpa only [hadj] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  change inner ℂ (u : H) y = inner ℂ x (v : H)
  calc
    inner ℂ (u : H) y = inner ℂ (u : H) (z • (v : H) - A v) := by rw [hv]
    _ = z * inner ℂ (u : H) (v : H) - inner ℂ (u : H) (A v) := by
      rw [inner_sub_right, inner_smul_right]
    _ = z * inner ℂ (u : H) (v : H) - inner ℂ (A u) (v : H) := by
      rw [← hformal u v]
    _ = z * inner ℂ (u : H) (v : H) -
          inner ℂ (star z • (u : H) - x) (v : H) := by rw [hAu]
    _ = inner ℂ x (v : H) := by rw [inner_sub_left, inner_smul_left]; simp

/-- The bounded nonreal resolvent of a self-adjoint operator is normal.
This follows from the adjoint and resolvent commutation identities, without
a spectral representation of the unbounded operator. -/
theorem nonrealResolvent_isStarNormal
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    IsStarNormal (nonrealResolvent A hA z hz) := by
  rw [isStarNormal_iff, nonrealResolvent_adjoint]
  exact nonrealResolvent_commute A hA (star z) z (star_im_ne_zero hz) hz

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
  apply ContinuousLinearMap.ext
  intro y
  let u : A.domain := nonrealShiftInverseDomain A hA z hz y
  have hy : z • (u : H) - A u = y := by
    exact shiftDomainMap_nonrealShiftInverseDomain A hA z hz y
  calc
    (cayleyTransform A hA (star z) (star_im_ne_zero hz) *
        cayleyTransform A hA z hz) y =
        cayleyTransform A hA (star z) (star_im_ne_zero hz)
          (star z • (u : H) - A u) := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hy]
            rw [cayleyTransform_shift_apply]
    _ = star (star z) • (u : H) - A u := by
      rw [cayleyTransform_shift_apply]
    _ = z • (u : H) - A u := by simp
    _ = y := hy
    _ = (1 : H →L[ℂ] H) y := by rfl

/-- The Cayley transform at a nonreal spectral parameter is unitary. -/
theorem cayleyTransform_mem_unitary
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    cayleyTransform A hA z hz ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  rw [cayleyTransform_adjoint]
  exact ⟨cayleyTransform_conj_comp A hA z hz,
    by simpa using cayleyTransform_conj_comp A hA (star z) (star_im_ne_zero hz)⟩

private theorem star_sub_ne_zero (z : ℂ) (hz : z.im ≠ 0) : star z - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im (sub_eq_zero.mp h)
  have he : -z.im = z.im := by simpa using him
  exact hz (by linarith)

private theorem cayleyTransform_sub_one
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    cayleyTransform A hA z hz - 1 =
      (star z - z) • nonrealResolvent A hA z hz := by
  unfold cayleyTransform
  abel

/-- The difference between the Cayley transform and the identity is a nonzero scalar
multiple of the resolvent. Thus the point 1 on the unit circle is not an eigenvalue,
even when it belongs to the spectrum of the transform. -/
theorem cayleyTransform_sub_one_injective
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    Function.Injective (cayleyTransform A hA z hz - 1 : H →L[ℂ] H) := by
  rw [cayleyTransform_sub_one]
  intro x y h
  apply nonrealResolvent_injective A hA z hz
  change (star z - z) • nonrealResolvent A hA z hz x =
    (star z - z) • nonrealResolvent A hA z hz y at h
  have h' := congrArg (fun v : H => (star z - z)⁻¹ • v) h
  change (star z - z)⁻¹ • ((star z - z) • nonrealResolvent A hA z hz x) =
    (star z - z)⁻¹ • ((star z - z) • nonrealResolvent A hA z hz y) at h'
  simp only [smul_smul, inv_mul_cancel₀ (star_sub_ne_zero z hz), one_smul] at h'
  exact h'

/-- The range of the Cayley transform minus the identity recovers the exact
domain of the unbounded self-adjoint operator (not just a dense core). -/
theorem cayleyTransform_sub_one_range
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    LinearMap.range (cayleyTransform A hA z hz - 1 : H →L[ℂ] H).toLinearMap =
      A.domain := by
  rw [cayleyTransform_sub_one]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change (star z - z) • nonrealResolvent A hA z hz y ∈ A.domain
    exact A.domain.smul_mem _ (nonrealResolvent_mem_domain A hA z hz y)
  · intro x hx
    have hmem : (star z - z)⁻¹ • x ∈ A.domain := A.domain.smul_mem _ hx
    rw [← nonrealResolvent_range A hA z hz] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    change (star z - z) • nonrealResolvent A hA z hz y = x
    change nonrealResolvent A hA z hz y = (star z - z)⁻¹ • x at hy
    rw [hy, smul_smul, mul_inv_cancel₀ (star_sub_ne_zero z hz), one_smul]

/-- The inverse Cayley formula on the exact generator domain, expressed without
a totalized inverse. If `u = (C - 1)y`, then
`A u = z u - (star z - z)y`. -/
theorem cayleyTransform_sub_one_apply_operator
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) (y : H)
    (u : A.domain) (hu : (u : H) = (cayleyTransform A hA z hz - 1) y) :
    A u = z • (u : H) - (star z - z) • y := by
  let R := nonrealResolvent A hA z hz
  let v : A.domain := ⟨R y, nonrealResolvent_mem_domain A hA z hz y⟩
  have hshift : z • (v : H) - A v = y :=
    smul_sub_apply_nonrealResolvent A hA z hz y
  have hv : u = (star z - z) • v := by
    apply Subtype.ext
    rw [hu, cayleyTransform_sub_one]
    rfl
  rw [hv, A.map_smul, ← hshift]
  change (star z - z) • A v =
    z • ((star z - z) • (v : H)) - (star z - z) • (z • (v : H) - A v)
  module

/-- A nonreal Cayley transform determines a self-adjoint operator uniquely,
including its domain. This is the injective direction of the Cayley correspondence. -/
theorem eq_of_cayleyTransform_eq
    (A B : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (z : ℂ) (hz : z.im ≠ 0) (h : cayleyTransform A hA z hz = cayleyTransform B hB z hz) :
    A = B := by
  have hdom : A.domain = B.domain := by
    rw [← cayleyTransform_sub_one_range A hA z hz, ← cayleyTransform_sub_one_range B hB z hz, h]
  apply LinearPMap.ext hdom
  intro x hxA hxB
  have hx : x ∈ LinearMap.range (cayleyTransform A hA z hz - 1 : H →L[ℂ] H).toLinearMap := by
    rw [cayleyTransform_sub_one_range A hA z hz]
    exact hxA
  obtain ⟨y, hy⟩ := hx
  have hyA : x = (cayleyTransform A hA z hz - 1) y := hy.symm
  have hyB : x = (cayleyTransform B hB z hz - 1) y := by rwa [← h]
  exact (cayleyTransform_sub_one_apply_operator A hA z hz y ⟨x, hxA⟩ hyA).trans
    (cayleyTransform_sub_one_apply_operator B hB z hz y ⟨x, hxB⟩ hyB).symm

end

end LinearPMap
