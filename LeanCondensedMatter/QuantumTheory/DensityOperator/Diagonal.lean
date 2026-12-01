import LeanCondensedMatter.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.Analysis.Operator.TraceClass.Spectral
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
  let T := HilbertBasis.diagonalOp b (fun i => (a i : ℂ))
  let hpos := HilbertBasis.diagonalOp_isPositive b a ha ha_nonneg
  let htrace := HilbertBasis.diagonalOp_isTraceClass b a ha ha_nonneg
  have hsum : htrace.realTrace hpos.isSelfAdjoint = ∑' i, a i :=
    (htrace.realTrace_eq_spectralTrace hpos.isSelfAdjoint).trans
      (HilbertBasis.spectralTrace_diagonalOp_eq_tsum b a ha ha_nonneg)
  have hne : T ≠ 0 := by
    intro hz
    have h := htrace.trace_congr (isTraceClass_zero (H := H)) hz
    rw [IsTraceClass.trace_zero, ← htrace.coe_realTrace hpos.isSelfAdjoint, hsum] at h
    exact hZ.ne' (by exact_mod_cast h)
  exact DensityOperator.normalizePositive T hpos htrace hne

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
  exact ρ.isTraceClass.hasSum_real_trace_comp_right_diagonal A.1 A.2 b w hρ
    (by simpa only [DensityOperator.expectation_apply] using
      (Complex.coe_selfAdjointEquiv
        ⟨ρ.expectation A.1, ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩).symm)

/-- A nonnegative diagonal weight of a density operator is at most one. -/
theorem DensityOperator.diagonal_weight_le_one (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (i : ι) :
    w i ≤ 1 := by
  have hs := ρ.isTraceClass.hasSum_diagonal_weights ρ.isSelfAdjoint b w happly
  simpa only [hs.tsum_eq, ρ.realTrace_op_eq_one] using
    hs.summable.le_tsum i (fun j _ => diagonal_weight_nonneg ρ.pos b w happly j)

/-- The normalized diagonal density operator acts by its normalized weight. -/
theorem diagonalDensityOperator_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i)
    (hZ : 0 < ∑' i, a i) (i : ι) :
    (diagonalDensityOperator b a ha ha_nonneg hZ).op (b i) =
      (Real.normalizedWeight a i : ℂ) • b i := by
  unfold diagonalDensityOperator
  rw [DensityOperator.normalizePositive_op, smul_apply,
    HilbertBasis.diagonalOp_apply_basis b _ (by simpa using ha),
    IsTraceClass.realTrace_eq_spectralTrace,
    HilbertBasis.spectralTrace_diagonalOp_eq_tsum b a ha ha_nonneg,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp [Real.normalizedWeight]

end QuantumTheory
