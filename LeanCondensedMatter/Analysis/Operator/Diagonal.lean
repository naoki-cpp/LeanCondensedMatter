import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation
import LeanCondensedMatter.Analysis.FunctionalCalculus.CFC
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import LeanCondensedMatter.Analysis.Operator.Ideals.Compact
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Hilbert-basis diagonal operators

This module constructs the bounded operator

`∑' i, a i • |b i⟩⟨b i|`

from a Hilbert basis `b` and an absolutely summable scalar family `a`. This neutral operator layer
is reused by Fredholm, density-state, and Gibbs constructions. It also records positivity for
summable nonnegative real coefficients, while trace-class and spectral consequences remain downstream.
-/

noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `i`th rank-one term of a diagonal operator in the Hilbert basis `b`. -/
def diagonalTerm (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (i : ι) : H →L[ℂ] H :=
  a i • InnerProductSpace.rankOne ℂ (b i) (b i)

/-- Absolute summability of the coefficients implies summability of the diagonal rank-one
operator series in operator norm. -/
theorem summable_diagonalTerm (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) : Summable (diagonalTerm b a) := by
  refine Summable.of_norm_bounded ha fun i => ?_
  simp [diagonalTerm, norm_smul, b.orthonormal.1 i]

/-- The totalized diagonal operator series with coefficients `a` in the Hilbert basis `b`.
Analytic results about its action and compactness state absolute summability explicitly. -/
def diagonalOp (b : HilbertBasis ι ℂ H) (a : ι → ℂ) : H →L[ℂ] H :=
  ∑' i, diagonalTerm b a i

/-- The diagonal operator acts on each basis vector by its corresponding coefficient. -/
theorem diagonalOp_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) (j : ι) :
    diagonalOp b a (b j) = a j • b j := by
  classical
  have hmap := (summable_diagonalTerm b a ha).hasSum.mapL
    (ContinuousLinearMap.apply ℂ H (b j))
  have htsum : (∑' i, diagonalTerm b a i (b j)) = a j • b j := by
    rw [tsum_eq_single j]
    · simp [diagonalTerm, InnerProductSpace.rankOne_apply,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    · intro i hij
      simp [diagonalTerm, InnerProductSpace.rankOne_apply, b.orthonormal.2 hij]
  calc
    diagonalOp b a (b j) = ∑' i, diagonalTerm b a i (b j) := hmap.tsum_eq.symm
    _ = a j • b j := htsum

/-- A diagonal operator with absolutely summable coefficients is compact. -/
theorem diagonalOp_isCompact (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) : IsCompactOperator (diagonalOp b a) := by
  refine isCompactOperator_of_tendsto (summable_diagonalTerm b a ha).hasSum
    (Filter.Eventually.of_forall fun s : Finset ι => ?_)
  change (∑ i ∈ s, diagonalTerm b a i) ∈ compactOperator (RingHom.id ℂ) H H
  exact Submodule.sum_mem _ fun i _ =>
    (InnerProductSpace.isCompactOperator_rankOne (b i) (b i)).smul (a i)

/-- A diagonal operator with summable real nonnegative coefficients is positive. -/
theorem diagonalOp_isPositive (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i) :
    (diagonalOp b (fun i => (a i : ℂ))).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  have hac : Summable fun i => ‖(a i : ℂ)‖ := by simpa using ha
  refine hasSum_le (fun i => ?_)
    (hasSum_zero : HasSum (fun _ : ι => (0 : H →L[ℂ] H)) 0)
    (summable_diagonalTerm b (fun i => (a i : ℂ)) hac).hasSum
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  have hcoeff : 0 ≤ (a i : ℂ) :=
    (RCLike.ofReal_nonneg (K := ℂ)).mpr (ha_nonneg i)
  simpa [diagonalTerm] using
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b i)).smul_of_nonneg hcoeff

/-- The diagonal expectation of the operator absolute value of a diagonal operator
is the norm of its corresponding complex weight. No summability is needed. -/
theorem diagonalExpectationValue_abs_of_diagonal (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (w : ι → ℂ) (hdiag : ∀ i, T (b i) = w i • b i) (i : ι) :
    ContinuousLinearMap.diagonalExpectationValue (CFC.abs T)
      (CFC.abs_nonneg T).isSelfAdjoint (b i) = ‖w i‖ := by
  have hadj : T.adjoint (b i) = (starRingEnd ℂ (w i)) • b i := by
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      hdiag j, inner_smul_left, inner_smul_right]
    by_cases h : j = i
    · subst j
      rfl
    · rw [b.orthonormal.2 h, mul_zero, mul_zero]
  have hsq : ((star T * T : H →L[ℂ] H) : H →ₗ[ℂ] H) (b i) =
      ((‖w i‖ ^ 2 : ℝ) : ℂ) • b i := by
    change (star T * T) (b i) = _
    rw [ContinuousLinearMap.mul_apply_eq_comp, Function.comp_apply, hdiag i,
      ContinuousLinearMap.star_eq_adjoint, map_smul, hadj, smul_smul,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnonneg : 0 ≤ star T * T := star_mul_self_nonneg T
  have habs : CFC.abs T (b i) = (‖w i‖ : ℂ) • b i := by
    rw [CFC.abs, CFC.sqrt_eq_real_sqrt _ hnonneg,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
    simpa only [Real.sqrt_sq (norm_nonneg (w i))] using
      (cfc_apply_eigenvector hnonneg.isSelfAdjoint hsq Real.continuous_sqrt)
  apply Complex.ofReal_injective
  rw [ContinuousLinearMap.coe_diagonalExpectationValue_right, habs,
    inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

end HilbertBasis
