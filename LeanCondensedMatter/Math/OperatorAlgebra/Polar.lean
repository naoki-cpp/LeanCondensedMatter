import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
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
