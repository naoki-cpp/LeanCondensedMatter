import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.CanonicalAnticommutationRelations
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.DenseEmbedding

set_option linter.style.header false

/-!
# Completed fermionic creation fields with square-summable coefficients

Write `C(v)` for creation and `C(v)†` for annihilation. The mixed CAR (Dereziński,
*Introduction to Representations of the CCR and CAR*, §5.7, Theorem 17(2)) give
`C(v)† C(v) ≤ ⟨v,v⟩ I`. This bounds finite sums in operator norm, so they extend to all
square-summable coefficients without a Fock-space lift of one-particle unitaries.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators

open Common (completedBasisState)

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

private def createFieldCore : (Mode →₀ ℂ) →ₗ[ℂ]
    (CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :=
  Finsupp.linearCombination ℂ completedCreate

private theorem createFieldCore_anticomm (v w : Mode →₀ ℂ) :
    ScalarExchange.qCommutator (-1 : ℂ) (star (createFieldCore v)) (createFieldCore w) =
      inner ℂ (Common.algebraicToCompleted v) (Common.algebraicToCompleted w) •
        ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := by
  classical
  simp only [createFieldCore, Finsupp.linearCombination_apply, Finsupp.sum,
    star_sum, star_smul, star_completedCreate]
  simp_rw [LinearMap.map_sum₂, map_sum,
    LinearMap.map_smul₂, map_smul, smul_smul, completedAnticomm_annihilate_create,
    smul_ite, smul_zero, Finset.sum_ite_eq]
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (Common.algebraicToCompleted v) (Common.algebraicToCompleted w)
  rw [hs.unique (hasSum_sum_of_ne_finset_zero (s := v.support) (fun i hi => by
    change inner ℂ (v i) (w i) = 0
    rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left])), Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = inner ℂ (v i) (w i) • _
  by_cases hi : i ∈ w.support
  · rw [ite_eq_left hi, RCLike.inner_apply, mul_comm]
    rfl
  · rw [ite_eq_right hi, Finsupp.notMem_support_iff.mp hi, inner_zero_right, zero_smul]

private theorem norm_le_of_mixed_car {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {C : H →L[ℂ] H} {u : V}
    (h : ScalarExchange.qCommutator (-1 : ℂ) (star C) C =
      inner ℂ u u • ContinuousLinearMap.id ℂ H) :
    ‖C‖ ≤ ‖u‖ := by
  simp only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add] at h
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    ((le_add_of_nonneg_right (mul_star_self_nonneg C)).trans_eq h) (star_mul_self_nonneg C)
  rw [CStarRing.norm_star_mul_self, norm_smul] at hle
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq]
  exact hle.trans ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (norm_inner_le_norm u u))

/-- Creation smeared with square-summable one-particle mode coefficients. The mode type may be
infinite. The extension is in operator norm, and its Hilbert adjoint gives annihilation. -/
def completedCreateField : Common.CompletedFock Mode →L[ℂ]
    (CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :=
  createFieldCore.extendOfNorm (Common.algebraicToCompleted (Config := Mode))

/-- The completed field extends the finite-support sum of the existing mode operators. -/
theorem completedCreateField_algebraicToCompleted (v : Mode →₀ ℂ) :
    completedCreateField (Common.algebraicToCompleted v) =
      ∑ i ∈ v.support, v i • completedCreate i := by
  exact LinearMap.extendOfNorm_eq Common.algebraicToCompleted_denseRange
    ⟨1, fun a => by
      simpa only [one_mul] using norm_le_of_mixed_car (createFieldCore_anticomm a a)⟩ v

/-- A mode basis vector recovers the original completed creation operator. -/
@[simp]
theorem completedCreateField_basisState (i : Mode) :
    completedCreateField (Common.completedBasisState i) = completedCreate i := by
  rw [← Common.algebraicToCompleted_basisState, completedCreateField_algebraicToCompleted]
  simp [Common.basisState]

/-- Creation fields anticommute for arbitrary square-summable one-particle coefficients. -/
theorem completedAnticomm_createField_createField (v w : Common.CompletedFock Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (completedCreateField v)
      (completedCreateField w) = 0 := by
  classical
  refine Common.algebraicToCompleted_denseRange.induction_on₂ ?_ ?_ v w
  · apply isClosed_eq
    · simp only [ScalarExchange.qCommutator_eq]
      fun_prop
    · fun_prop
  · intro a b
    rw [completedCreateField_algebraicToCompleted, completedCreateField_algebraicToCompleted]
    simp_rw [LinearMap.map_sum₂, map_sum, LinearMap.map_smul₂, map_smul,
      completedAnticomm_create_create, smul_zero, Finset.sum_const_zero]

/-- The mixed CAR for square-summable coefficients: `{c(v)†, c(w)} = ⟨v,w⟩ I`, where
`c` denotes the creation field and the inner product is conjugate-linear in its first argument. -/
theorem completedAnticomm_adjoint_createField (v w : Common.CompletedFock Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (star (completedCreateField v))
      (completedCreateField w) =
        inner ℂ v w • ContinuousLinearMap.id ℂ (CompletedFockSpace Mode) := by
  refine Common.algebraicToCompleted_denseRange.induction_on₂ ?_ ?_ v w
  · apply isClosed_eq
    · simp only [ScalarExchange.qCommutator_eq]
      fun_prop
    · fun_prop
  · intro a b
    simpa only [completedCreateField_algebraicToCompleted, createFieldCore,
      Finsupp.linearCombination_apply, Finsupp.sum] using createFieldCore_anticomm a b

/-- The adjoint creation field annihilates the vacuum, including for infinite-support
one-particle coefficients. -/
theorem adjoint_completedCreateField_vacuum (v : Common.CompletedFock Mode) :
    star (completedCreateField v) (completedBasisState (vacuum : Occupation Mode)) = 0 := by
  classical
  refine Common.algebraicToCompleted_denseRange.induction_on v ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro a
    simp [completedCreateField_algebraicToCompleted, star_sum, star_smul,
      star_completedCreate, vacuum]

/-- Creating from the vacuum preserves the one-particle inner product. -/
theorem inner_completedCreateField_vacuum (v w : Common.CompletedFock Mode) :
    inner ℂ (completedCreateField v (completedBasisState (vacuum : Occupation Mode)))
      (completedCreateField w (completedBasisState (vacuum : Occupation Mode))) =
        inner ℂ v w := by
  have h := congrArg (fun T : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode =>
    T (completedBasisState (vacuum : Occupation Mode)))
      (completedAnticomm_adjoint_createField v w)
  simp only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add, add_apply,
    mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply,
    adjoint_completedCreateField_vacuum, map_zero, add_zero] at h
  rw [← ContinuousLinearMap.adjoint_inner_right (completedCreateField v),
    ← ContinuousLinearMap.star_eq_adjoint, h, inner_smul_right,
    Common.inner_completedBasisState_left, Common.completedBasisState_apply_self, mul_one]

/-- The fermionic creation field attains its operator norm on the unit vacuum. -/
theorem norm_completedCreateField (v : Common.CompletedFock Mode) :
    ‖completedCreateField v‖ = ‖v‖ := by
  apply le_antisymm
  · exact norm_le_of_mixed_car (completedAnticomm_adjoint_createField v v)
  · have hv := (completedCreateField v).le_opNorm (completedBasisState vacuum)
    rw [Common.norm_completedBasisState, mul_one] at hv
    have heq : ‖completedCreateField v (completedBasisState vacuum)‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [@norm_sq_eq_re_inner ℂ, inner_completedCreateField_vacuum, @norm_sq_eq_re_inner ℂ]
    exact heq.symm.le.trans hv

end

end SecondQuantization.Fermionic
