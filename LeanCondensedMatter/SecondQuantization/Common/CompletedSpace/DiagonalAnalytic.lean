import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option linter.style.header false

/-!
# Analytic properties of generic completed diagonal operators

This file owns the statistics-independent analytic theory of maximal diagonal multiplication
operators on `Common.CompletedFock Config`: dense domain, closedness, exact adjoint, and
self-adjointness for conjugation-fixed weights.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*}

/-- Uniformly bounded diagonal multiplication by nonnegative real weights is positive. -/
theorem completedBoundedDiagonalOperator_isPositive_of_nonneg
    (w : Config → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ c, ‖(w c : ℂ)‖ ≤ C) (hnonneg : ∀ c, 0 ≤ w c) :
    (completedBoundedDiagonalOperator (fun c => (w c : ℂ)) hC hbound).IsPositive := by
  let T : CompletedFock Config →L[ℂ] CompletedFock Config :=
    completedBoundedDiagonalOperator (fun c => (w c : ℂ)) hC hbound
  change T.IsPositive
  rw [ContinuousLinearMap.isPositive_def]
  constructor
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun c => ?_
    change inner ℂ ((RCLike.ofReal (w c) : ℂ) • x c) (y c) =
      inner ℂ (x c) ((RCLike.ofReal (w c) : ℂ) • y c)
    rw [inner_smul_real_left, inner_smul_real_right]
  · intro x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum]
    rw [← RCLike.reCLM_apply, RCLike.reCLM.map_tsum (lp.summable_inner (T x) x)]
    refine tsum_nonneg fun c => ?_
    change 0 ≤ RCLike.re (inner ℂ ((RCLike.ofReal (w c) : ℂ) • x c) (x c))
    rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact mul_nonneg (hnonneg c) (sq_nonneg _)

/-- The maximal diagonal operator is densely defined for every scalar configuration weight. -/
theorem completedDiagonalOperator_denseDomain (w : Config → ℂ) :
    Dense (((completedDiagonalOperator w).domain : Submodule ℂ (CompletedFock Config)) :
      Set (CompletedFock Config)) := by
  apply Dense.mono ?_ algebraicToCompleted_denseRange
  rintro _ ⟨x, rfl⟩
  exact algebraicToCompleted_mem_completedDiagonalDomain w x

private theorem completedDiagonalOperator_isFormalAdjoint_conj (w : Config → ℂ) :
    (completedDiagonalOperator w).IsFormalAdjoint
      (completedDiagonalOperator fun c => star (w c)) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro c
  rw [completedDiagonalOperator_apply, completedDiagonalOperator_apply]
  simp [mul_assoc, mul_left_comm]

private theorem completedDiagonalOperator_adjoint_apply (w : Config → ℂ)
    (y : (completedDiagonalOperator w).adjoint.domain) (c : Config) :
    (completedDiagonalOperator w).adjoint y c =
      star (w c) * (y : CompletedFock Config) c := by
  let e : (completedDiagonalOperator w).domain :=
    ⟨completedBasisState c, completedBasisState_mem_completedDiagonalDomain w c⟩
  have h := ((completedDiagonalOperator w).adjoint_isFormalAdjoint
    (completedDiagonalOperator_denseDomain w)).symm e y
  have he : completedDiagonalOperator w e = w c • completedBasisState c := by
    exact completedDiagonalOperator_basisState w c
  rw [he] at h
  change inner ℂ (w c • completedBasisState c) (y : CompletedFock Config) =
    inner ℂ (completedBasisState c) ((completedDiagonalOperator w).adjoint y) at h
  rw [inner_smul_left, inner_completedBasisState_left, inner_completedBasisState_left] at h
  exact h.symm

/-- The adjoint of a maximal diagonal multiplication operator is exactly multiplication by the
complex-conjugated weight on its maximal weighted `ℓ²` domain. -/
theorem completedDiagonalOperator_adjoint_eq (w : Config → ℂ) :
    (completedDiagonalOperator w).adjoint =
      completedDiagonalOperator (fun c => star (w c)) := by
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro y hy
      change y ∈ completedDiagonalDomain (fun c => star (w c))
      rw [mem_completedDiagonalDomain_iff]
      let y' : (completedDiagonalOperator w).adjoint.domain := ⟨y, hy⟩
      convert (lp.memℓp ((completedDiagonalOperator w).adjoint y')) using 1
      funext c
      exact (completedDiagonalOperator_adjoint_apply w y' c).symm
    · intro x y hxy
      ext c
      rw [completedDiagonalOperator_adjoint_apply, completedDiagonalOperator_apply]
      change star (w c) * (x : CompletedFock Config) c =
        star (w c) * (y : CompletedFock Config) c
      rw [hxy]
  · exact (completedDiagonalOperator_isFormalAdjoint_conj w).le_adjoint
      (completedDiagonalOperator_denseDomain w)

/-- A maximal diagonal multiplication operator is closed for an arbitrary complex weight. -/
theorem completedDiagonalOperator_isClosed (w : Config → ℂ) :
    (completedDiagonalOperator w).IsClosed := by
  have h := LinearPMap.adjoint_isClosed
    (T := completedDiagonalOperator (fun c => star (w c)))
    (completedDiagonalOperator_denseDomain _)
  simpa only [completedDiagonalOperator_adjoint_eq, star_star] using h

/-- A diagonal operator whose weights are fixed by complex conjugation is formally symmetric. -/
theorem completedDiagonalOperator_isFormalAdjoint_self (w : Config → ℂ)
    (hw : ∀ c, star (w c) = w c) :
    (completedDiagonalOperator w).IsFormalAdjoint (completedDiagonalOperator w) := by
  simpa only [funext hw] using completedDiagonalOperator_isFormalAdjoint_conj w

/-- A maximal diagonal operator with conjugation-fixed weights is self-adjoint. -/
theorem completedDiagonalOperator_isSelfAdjoint_of_star (w : Config → ℂ)
    (hw : ∀ c, star (w c) = w c) :
    IsSelfAdjoint (completedDiagonalOperator w) := by
  rw [LinearPMap.isSelfAdjoint_def, completedDiagonalOperator_adjoint_eq, funext hw]

end
end Common
end SecondQuantization
