import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

set_option linter.style.header false

/-!
# Polar factor for bounded operators

For a bounded endomorphism `T`, the polar partial isometry `U` satisfies
`U U† U = U`, `U |T| = T` and `U† T = |T|`. Its construction extends the
isometry on the range of `|T|` by zero on the orthogonal complement. Its initial
and final projections are the projections onto the closures of the ranges of
`|T|` and `T`, respectively (Nayak, Corollary 2.2).
-/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_cfcAbs_apply_eq (T : H →L[ℂ] H) (x : H) :
    ‖CFC.abs T x‖ = ‖T x‖ := by
  have h : (ContinuousLinearMap.adjoint (CFC.abs T)).comp (CFC.abs T) =
      (ContinuousLinearMap.adjoint T).comp T := by
    change star (CFC.abs T) * CFC.abs T = star T * T
    rw [(CFC.abs_nonneg T).isSelfAdjoint.star_eq, CFC.abs_mul_abs]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [apply_norm_sq_eq_inner_adjoint_left (CFC.abs T), apply_norm_sq_eq_inner_adjoint_left T, h]

/-- Polar decomposition with the standard initial and final projections. These
are closed-range projections; the ranges themselves need not be closed. -/
theorem exists_polarPartialIsometry (T : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H,
      U * star U * U = U ∧
      U * CFC.abs T = T ∧
      star U * T = CFC.abs T ∧
      ‖U‖ ≤ 1 ∧
      star U * U = (CFC.abs T).range.topologicalClosure.starProjection ∧
      U * star U = T.range.topologicalClosure.starProjection := by
  let A : H →L[ℂ] H := CFC.abs T
  let R : Submodule ℂ H := LinearMap.range A.toLinearMap
  let C : Submodule ℂ H := R.topologicalClosure
  let j : R →ₗ[ℂ] C := Submodule.inclusion R.le_topologicalClosure
  have hAxC (x : H) : A x ∈ C :=
    R.le_topologicalClosure (LinearMap.mem_range_self A.toLinearMap x)
  have hj_dense : DenseRange j := by
    change DenseRange (Set.inclusion (show (R : Set H) ⊆ (C : Set H) from R.le_topologicalClosure))
    rw [denseRange_inclusion_iff]
    simpa [C, Submodule.topologicalClosure_coe]
  have hbound : ∃ c : ℝ, ∀ x : H, ‖T x‖ ≤ c * ‖A x‖ := by
    refine ⟨1, fun x => ?_⟩
    rw [one_mul, norm_cfcAbs_apply_eq]
  let f : R →L[ℂ] H := T.toLinearMap.compLeftInverse A.toLinearMap
  let y (x : H) : R := ⟨A x, LinearMap.mem_range_self A.toLinearMap x⟩
  have hf (x : H) : f (y x) = T x :=
    LinearMap.compLeftInverse_apply_of_bdd T.toLinearMap A.toLinearMap hbound x (A x) rfl
  have hf_norm (z : R) : ‖f z‖ = ‖j z‖ := by
    obtain ⟨z, x, rfl⟩ := z
    exact (congrArg norm (hf x)).trans (norm_cfcAbs_apply_eq T x).symm
  letI : CompleteSpace C := R.isClosed_topologicalClosure.completeSpace_coe
  let V : C →ₗᵢ[ℂ] H := f.toLinearMap.extendOfIsometry hj_dense hf_norm
  let U : H →L[ℂ] H := V.toContinuousLinearMap.comp C.orthogonalProjectionOnto
  have hleft : U * A = T := by
    apply ContinuousLinearMap.ext
    intro x
    change V (C.orthogonalProjectionOnto (A x)) = T x
    rw [show C.orthogonalProjectionOnto (A x) = j (y x) from
      C.orthogonalProjectionOnto_mem_subspace_eq_self (j (y x))]
    exact (LinearMap.extendOfIsometry_eq f.toLinearMap hj_dense hf_norm (y x)).trans (hf x)
  have hUU : star U * U = C.starProjection := by
    change (adjoint U).comp U = C.subtypeL.comp C.orthogonalProjectionOnto
    unfold U
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
      ← ContinuousLinearMap.comp_assoc]
    rw [ContinuousLinearMap.comp_assoc C.subtypeL
      (ContinuousLinearMap.adjoint V.toContinuousLinearMap) V.toContinuousLinearMap]
    rw [LinearIsometry.adjoint_comp_self V]
    rfl
  have hpartial : U * star U * U = U := by
    rw [mul_assoc, hUU]
    exact ContinuousLinearMap.ext fun x => congrArg V
      (Submodule.orthogonalProjectionOnto_starProjection_of_le (le_refl C) x)
  have hright : star U * T = A := by
    rw [← hleft, ← mul_assoc, hUU]
    exact ContinuousLinearMap.ext fun x => C.starProjection_eq_self_iff.mpr (hAxC x)
  have hcontract : ‖U‖ ≤ 1 := by
    refine (V.toContinuousLinearMap.opNorm_comp_le C.orthogonalProjectionOnto).trans ?_
    simpa only [one_mul] using
      mul_le_mul V.norm_toContinuousLinearMap_le C.orthogonalProjectionOnto_norm_le
        (norm_nonneg _) zero_le_one
  let Q := U * star U
  let D := T.range.topologicalClosure
  have hproj : IsStarProjection Q := isStarProjection_iff'.mpr
    ⟨by dsimp [Q]; rw [← mul_assoc, hpartial], by simp [Q]⟩
  obtain ⟨hQ, hQeq⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  letI : Q.range.HasOrthogonalProjection := hQ
  have hmap : R.map U.toLinearMap = T.range := by
    rw [← LinearMap.range_comp]
    change (U * A).range = T.range
    rw [hleft]
  have hup : U * C.starProjection = U := by rw [← hUU, ← mul_assoc, hpartial]
  have hQT : Q * T = T := by rw [← hleft, ← mul_assoc, hpartial]
  have hR : Q.range = D := by
    refine le_antisymm ?_ (T.range.topologicalClosure_minimal ?_ ?_)
    · calc
        Q.range ≤ U.range := LinearMap.range_comp_le_range (star U).toLinearMap U.toLinearMap
        _ = C.map U.toLinearMap := by
          rw [← C.range_starProjection, ← LinearMap.range_comp]
          exact congrArg (fun F : H →L[ℂ] H => F.range) hup.symm
        _ ≤ D := by simpa only [hmap] using R.topologicalClosure_map U
    · rw [← hQT]
      exact LinearMap.range_comp_le_range T.toLinearMap Q.toLinearMap
    · rw [← Q.range.orthogonal_orthogonal]
      exact Submodule.isClosed_orthogonal _
  exact ⟨U, hpartial, hleft, hright, hcontract, hUU,
    hQeq.trans (Submodule.starProjection_inj.mpr hR)⟩

/-- The polar factor is unique once it is supported on the closed range of `|T|`.
Agreement on the range alone does not constrain its orthogonal complement. -/
theorem eq_of_polarFactorization {T U V : H →L[ℂ] H}
    (hU : U * CFC.abs T = T) (hV : V * CFC.abs T = T)
    (hsU : U * (CFC.abs T).range.topologicalClosure.starProjection = U)
    (hsV : V * (CFC.abs T).range.topologicalClosure.starProjection = V) : U = V := by
  have heq : (↑((CFC.abs T).range.topologicalClosure) : Set H) ⊆ {x | U x = V x} := by
    refine closure_minimal ?_ (isClosed_eq U.continuous V.continuous)
    rintro z ⟨x, rfl⟩
    change U (CFC.abs T x) = V (CFC.abs T x)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hU, hV]
  apply ContinuousLinearMap.ext
  intro x
  rw [← hsU, ← hsV, mul_apply_eq_comp, mul_apply_eq_comp]
  exact heq ((CFC.abs T).range.topologicalClosure.starProjection_apply_mem x)

/-- The diagonal of the operator absolute value is the absolute pairing with a polar factor. -/
theorem diagonalExpectationValue_abs_eq_norm_inner_left_of_polar
    {T : H →L[ℂ] H} (U : H →L[ℂ] H)
    (hU : star U * T = CFC.abs T) (x : H) :
    diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint x =
      ‖inner ℂ (U x) (T x)‖ := by
  have hdiag :
      (diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint x : ℂ) =
        inner ℂ (U x) (T x) := by
    rw [coe_diagonalExpectationValue_right, ← hU, mul_apply_eq_comp]
    exact ContinuousLinearMap.adjoint_inner_right U x (T x)
  have hnonneg := diagonalExpectationValue_nonneg
    (CFC.abs T) (nonneg_iff_isPositive.mp (CFC.abs_nonneg T)) x
  rw [← hdiag, Complex.norm_real, Real.norm_of_nonneg hnonneg]

end ContinuousLinearMap

open Filter Topology

section LocalSquareRoot

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

/-- The square root branch at one in a real Banach star algebra.
It preserves the commutant and self-adjointness near the identity. -/
theorem exists_local_squareRoot :
    ∃ R : A → A, R 1 = 1 ∧ ∀ᶠ a in 𝓝 (1 : A),
      ContDiffAt ℝ ⊤ R a ∧ IsUnit (R a) ∧ R a * R a = a ∧
      (IsSelfAdjoint a → IsSelfAdjoint (R a)) ∧
      ∀ b : A, Commute a b → Commute (R a) b := by
  let f : A → A := fun x => x + x * x
  have hf : ContDiffAt ℝ ⊤ f 0 := contDiffAt_id.add (contDiffAt_id.mul contDiffAt_id)
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : A)
    convert hi.add (hi.mul' hi) using 1
    ext x
    simp
  let g := hf.localInverse hd (by simp)
  have h0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by
    simpa only [h0] using hf.localInverse_apply_image hd (by simp)
  have hg : ContDiffAt ℝ ⊤ g 0 := by
    simpa only [h0] using hf.to_localInverse hd (by simp)
  let t : A → A := fun a => (4 : ℝ)⁻¹ • (a - 1)
  have ht : ContDiff ℝ ⊤ t := contDiff_const.smul (contDiff_id.sub contDiff_const)
  have ht1 : t 1 = 0 := by simp [t]
  let r := fun a => g (t a)
  let R := fun a => 1 + r a + r a
  have hr : Tendsto r (𝓝 1) (𝓝 0) := by
    have h := (hg.continuousAt.tendsto).comp
      (show Tendsto t (𝓝 1) (𝓝 0) by simpa only [ht1] using ht.continuous.tendsto 1)
    rwa [hg0] at h
  have hR : Tendsto R (𝓝 1) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : A))).add hr).add hr
  refine ⟨R, by simp [R, r, ht1, hg0], ?_⟩
  have ht' : Tendsto t (𝓝 1) (𝓝 0) := by
    simpa only [ht1] using ht.continuous.tendsto 1
  have hfg : ∀ᶠ x in 𝓝 (0 : A), f (g x) = x := by
    simpa only [h0] using (hf.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  have hgf : ∀ᶠ x in 𝓝 (0 : A), g (f x) = x :=
    (hf.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  have hs : Tendsto (fun a => star (r a)) (𝓝 1) (𝓝 0) := by simpa using hr.star
  filter_upwards [ht'.eventually (hg.eventually (by simp)), ht'.eventually hfg,
    hs.eventually hgf, hr.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)),
    hR.eventually (Units.isOpen.mem_nhds (show IsUnit (1 : A) from isUnit_one))]
    with a hga hfa hsa hsmall hunit
  change f (r a) = t a at hfa
  have hra : ContDiffAt ℝ ⊤ r a := hga.comp a ht.contDiffAt
  refine ⟨(contDiffAt_const.add hra).add hra, hunit, ?_, ?_, ?_⟩
  · calc
      R a * R a = 1 + (4 : ℝ) • f (r a) := by
        simp only [R, f, mul_add, add_mul, mul_one, one_mul, show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num,
          add_smul, one_smul]
        abel
      _ = a := by
        rw [hfa]
        unfold t
        rw [smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0), add_comm, sub_add_cancel]
  · intro ha
    have hx : star (r a) = r a := by
      have he : f (star (r a)) = star (f (r a)) := by simp [f]
      change g (f (star (r a))) = star (r a) at hsa
      rw [he, hfa, show star (t a) = t a by simp [t, ha.star_eq]] at hsa
      exact hsa.symm
    show star (R a) = R a
    simp only [R, star_add, star_one, hx]
  · intro b hab
    have he : f (r a) * b = b * f (r a) := by
      rw [hfa]
      simp only [t, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hab.eq]
    let c := r a * b - b * r a
    have hc : c = -(r a * c + c * r a) := by
      unfold f at he
      rw [add_mul, mul_add] at he
      unfold c
      rw [eq_neg_iff_add_eq_zero]
      calc
        _ = (r a * b + r a * r a * b) - (b * r a + b * (r a * r a)) := by
          simp only [mul_sub, sub_mul, mul_assoc]
          abel
        _ = 0 := sub_eq_zero.mpr he
    have hn : ‖r a‖ < 1/2 := by simpa [Metric.mem_ball] using hsmall
    have hle : ‖c‖ ≤ ‖r a‖ * ‖c‖ + ‖c‖ * ‖r a‖ := by
      calc
        _ = ‖r a * c + c * r a‖ := (congrArg norm hc).trans (norm_neg _)
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hc0 : c = 0 := by
      by_contra hne
      nlinarith [mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hne)]
    have hcomm : Commute (r a) b := sub_eq_zero.mp hc0
    exact ((Commute.one_left b).add_left hcomm).add_left hcomm

end LocalSquareRoot
