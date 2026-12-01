import LeanCondensedMatter.Analysis.Operator.Spectral.EigenvectorFamily
import LeanCondensedMatter.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Diagonal density operators

Construction, spectral diagonalization, and expectation formulas for density operators in Hilbert bases.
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

/-- A real eigenvalue appearing in a diagonalization of a positive density operator is
nonnegative. -/
theorem DensityOperator.diagonal_weight_nonneg (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) (i : ι) :
    0 ≤ w i :=
  ContinuousLinearMap.diagonal_weight_nonneg ρ.pos b w hρ i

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

/-- A trace-class density operator diagonal in a Hilbert basis has an absolutely
convergent expectation series, which may be regrouped by any map of basis labels.
This does not assert trace continuity in the operator norm. -/
theorem DensityOperator.expectation_eq_tsum_fiberwise (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    {κ : Type*} (f : ι → κ) :
    ρ.expectation A =
      ∑' k : κ, ∑' i : {i : ι // f i = k},
        (w i.val : ℂ) * inner ℂ (b i.val) (A (b i.val)) :=
  ((ρ.hasSum_expectation_diagonal A b w hρ).tsum_fiberwise f).tsum_eq.symm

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

/-- The real-valued observable expectation is the `tsum` of the weighted diagonal values. -/
theorem DensityOperator.real_expectation_eq_tsum_diagonal (ρ : DensityOperator H)
    (A : Observable H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩ =
      ∑' i, w i * diagonalExpectationValue A.1 A.2 (b i) :=
  (ρ.hasSum_real_expectation_diagonal A b w hρ).tsum_eq.symm

/-- If a density operator is diagonal in a Hilbert basis, its weights sum to one. -/
theorem DensityOperator.hasSum_diagonal_weights (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum w 1 := by
  simpa only [ρ.realTrace_op_eq_one] using
    ρ.isTraceClass.hasSum_diagonal_weights ρ.isSelfAdjoint b w happly

/-- Uniformly bounded operator families have continuous density expectations when their diagonal
matrix coefficients are continuous. Operator-norm continuity is not required. -/
theorem DensityOperator.continuous_expectation_of_diagonal
    {T : Type*} [TopologicalSpace T] (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (F : T → (H →L[ℂ] H)) (C : ℝ) (hbound : ∀ t, ‖F t‖ ≤ C)
    (hcoeff : ∀ i, Continuous (fun t => inner ℂ (b i) (F t (b i)))) :
    Continuous (fun t => ρ.expectation (F t)) := by
  change Continuous (fun t => (ρ.isTraceClass.comp_right (F t)).trace)
  exact ρ.isTraceClass.continuous_trace_comp_right_of_diagonal ρ.pos b w hρ F C hbound hcoeff

/-- A nonnegative diagonal weight of a density operator is at most one. -/
theorem DensityOperator.diagonal_weight_le_one (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (i : ι) :
    w i ≤ 1 := by
  have hw_nonneg : ∀ j, 0 ≤ w j :=
    ρ.diagonal_weight_nonneg b w happly
  have hs := (ρ.hasSum_diagonal_weights b w happly).summable
  calc
    w i ≤ ∑' j, w j := hs.le_tsum i (fun j _ => hw_nonneg j)
    _ = 1 := (ρ.hasSum_diagonal_weights b w happly).tsum_eq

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
