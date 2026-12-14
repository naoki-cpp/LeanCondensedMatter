import LeanCondensedMatter.Math.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.Math.OperatorTheory.Diagonal
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation

/-!
# Diagonal density operators

Normalized diagonal density construction and expectation formulas in Hilbert bases.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalize summable nonnegative diagonal weights to obtain a density operator. -/
def diagonalDensityOperator (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i)
    (hZ : 0 < ∑' i, a i) : DensityOperator H := by
  let p := Real.normalizedWeight a
  have hp := Real.summable_norm_normalizedWeight a ha
  have hpc : Summable fun i => ‖(p i : ℂ)‖ := by simpa only [Complex.norm_real] using hp
  have hdiag := b.diagonalOp_apply_basis (fun i => (p i : ℂ)) hpc
  have ht := (isTraceClass_iff_summable_diagonal_weights b _ hdiag).2 hpc
  refine ⟨_, b.diagonalOp_isPositive p hp (Real.normalizedWeight_nonneg a ha_nonneg), ht, ?_⟩
  apply (ht.hasSum_complex_diagonal_weights b _ hdiag).unique
  simpa only [Complex.ofReal_one] using
    Complex.hasSum_ofReal.mpr (Real.hasSum_normalizedWeight a (Summable.of_norm ha) hZ.ne')

/-- The diagonal expectation series is absolutely summable and has sum equal to the canonical
complex density-state expectation. -/
theorem DensityOperator.hasSum_expectation_diagonal (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum (fun i => (w i : ℂ) * inner ℂ (b i) (A (b i))) (ρ.expectation A) := by
  rw [ρ.expectation_apply]
  exact ρ.isTraceClass.hasSum_trace_comp_right_diagonal A b (fun i => (w i : ℂ)) hρ

/-- Dimension-independent diagonal expectation formula over a Hilbert basis. -/
theorem DensityOperator.expectation_eq_tsum_diagonal (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    ρ.expectation A = ∑' i, (w i : ℂ) * inner ℂ (b i) (A (b i)) :=
  (ρ.hasSum_expectation_diagonal A b w hρ).tsum_eq.symm

/-- For an observable, the same diagonal formula is a lossless real-valued series. -/
theorem DensityOperator.hasSum_real_expectation_diagonal (ρ : DensityOperator H)
    (A : Observable H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum (fun i => w i * diagonalExpectationValue A.1 A.2 (b i))
      (Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩) := by
  apply Complex.hasSum_ofReal.mp
  rw [Complex.coe_selfAdjointEquiv]
  simpa only [Complex.ofReal_mul, coe_diagonalExpectationValue_right] using
    ρ.hasSum_expectation_diagonal A.1 b w hρ

/-- If a density operator and an observable share a Hilbert eigenbasis, the products of
their real eigenvalues sum to the real trace expectation. -/
theorem DensityOperator.hasSum_real_expectation_common_eigenbasis (ρ : DensityOperator H)
    (A : Observable H) (b : HilbertBasis ι ℂ H) (w E : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (hE : ∀ i, A.1 (b i) = (E i : ℂ) • b i) :
    HasSum (fun i => w i * E i)
      (Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩) := by
  refine HasSum.congr_fun (ρ.hasSum_real_expectation_diagonal A b w hρ) fun i => ?_
  have hdiag : diagonalExpectationValue A.1 A.2 (b i) = E i := by
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, hE i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [hdiag]

/-- The normalized diagonal density operator acts by its normalized weight. -/
theorem diagonalDensityOperator_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i)
    (hZ : 0 < ∑' i, a i) (i : ι) :
    (diagonalDensityOperator b a ha ha_nonneg hZ).op (b i) =
      (Real.normalizedWeight a i : ℂ) • b i :=
  b.diagonalOp_apply_basis (fun j => (Real.normalizedWeight a j : ℂ))
    (by simpa only [Complex.norm_real] using Real.summable_norm_normalizedWeight a ha) i

end QuantumTheory
