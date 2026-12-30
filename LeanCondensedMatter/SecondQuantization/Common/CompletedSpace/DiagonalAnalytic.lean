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

open scoped ComplexOrder in
/-- Uniformly bounded diagonal multiplication by nonnegative real weights is positive. -/
theorem completedBoundedDiagonalOperator_isPositive_of_nonneg
    (w : Config → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ c, ‖(w c : ℂ)‖ ≤ C) (hnonneg : ∀ c, 0 ≤ w c) :
    (completedBoundedDiagonalOperator (fun c => (w c : ℂ)) hC hbound).IsPositive := by
  have hp (c : Config) : ((w c : ℂ) • (1 : ℂ →L[ℂ] ℂ)).IsPositive :=
    ContinuousLinearMap.isPositive_one.smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (hnonneg c))
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun x => ?_
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (completedBoundedDiagonalOperator (fun c => (w c : ℂ)) hC hbound x) x
  have h := hasSum_le (fun c => (hp c).inner_nonneg_left (x c)) hasSum_zero hs
  exact ⟨(Complex.eq_re_of_ofReal_le (r := 0) h).symm, (Complex.nonneg_iff.mp h).1⟩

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
  have hl := lp.hasSum_inner (𝕜 := ℂ) (completedDiagonalOperator w x) y.val
  have hr := lp.hasSum_inner (𝕜 := ℂ) x.val (completedDiagonalOperator (fun c => star (w c)) y)
  refine hl.unique (hr.congr_fun ?_)
  intro c
  simp [mul_assoc, mul_left_comm]

/-- The adjoint of a maximal diagonal multiplication operator is exactly multiplication by the
complex-conjugated weight on its maximal weighted `ℓ²` domain. -/
theorem completedDiagonalOperator_adjoint_eq (w : Config → ℂ) :
    (completedDiagonalOperator w).adjoint =
      completedDiagonalOperator (fun c => star (w c)) := by
  have hd := completedDiagonalOperator_denseDomain w
  have hle := (completedDiagonalOperator_isFormalAdjoint_conj w).le_adjoint hd
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  let z : (completedDiagonalOperator w).adjoint.domain := ⟨y, hy⟩
  change y ∈ completedDiagonalDomain (fun c => star (w c))
  rw [mem_completedDiagonalDomain_iff]
  convert lp.memℓp ((completedDiagonalOperator w).adjoint z) using 1
  funext c
  have h := ((completedDiagonalOperator w).adjoint_isFormalAdjoint hd).symm
    ⟨completedBasisState c, completedBasisState_mem_completedDiagonalDomain w c⟩ z
  simp only [completedDiagonalOperator_basisState, inner_smul_left,
    inner_completedBasisState_left] at h
  exact h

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
