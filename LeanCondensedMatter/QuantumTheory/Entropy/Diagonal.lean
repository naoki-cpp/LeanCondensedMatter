import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal
import LeanCondensedMatter.QuantumTheory.Entropy.Basic

/-!
# Entropy of diagonal density operators

Entropy-specific Hilbert-basis formulas for diagonal density states. General diagonal-state
normalization, basis-action, and expectation formulas are owned by
`QuantumTheory.DensityOperator.Diagonal` and the general trace-class spectral API.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A convergent diagonal Shannon-entropy series gives finite von Neumann entropy with
the same real value. Trace-classness of the entropy operator is derived internally. -/
theorem DensityOperator.vonNeumannEntropy_ne_top_and_toReal_eq_of_hasSum_diagonal
    (ρ : DensityOperator H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) {S : ℝ}
    (hsum : HasSum (fun i => Real.negMulLog (w i)) S) :
    vonNeumannEntropy ρ ≠ ⊤ ∧ (vonNeumannEntropy ρ).toReal = S := by
  have hw_nonneg (i : ι) : 0 ≤ w i := by
    have h := ρ.pos.re_inner_nonneg_right (b i)
    rw [happly i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    simpa using h
  have hs : HasSum w 1 := by
    simpa only [ρ.realTrace_op_eq_one] using
      ρ.isTraceClass.hasSum_diagonal_weights ρ.isSelfAdjoint b w happly
  have hw_le_one := Real.weight_le_of_hasSum hs hw_nonneg
  have hn (i : ι) : 0 ≤ Real.negMulLog (w i) :=
    Real.negMulLog_nonneg (hw_nonneg i) (hw_le_one i)
  have hdiag (i : ι) : entropyOp ρ (b i) = (Real.negMulLog (w i) : ℂ) • b i :=
    entropyOp_apply_eigenvector ρ (happly i)
  have htrace : IsTraceClass (entropyOp ρ) :=
    (isTraceClass_iff_summable_diagonal_weights b _ hdiag).2 (by
      simpa using hsum.summable.norm)
  have hEntropySum := htrace.hasSum_diagonal_weights (entropyOp_isSelfAdjoint ρ) b _ hdiag
  have htrace_eq : htrace.realTrace (entropyOp_isSelfAdjoint ρ) = S :=
    hEntropySum.unique hsum
  have htrace_nonneg : 0 ≤ htrace.realTrace (entropyOp_isSelfAdjoint ρ) := by
    rw [← hEntropySum.tsum_eq]
    exact tsum_nonneg hn
  have hEntropyBridge := vonNeumannEntropy_eq_ofReal_entropyOp_realTrace ρ htrace
  constructor
  · rw [hEntropyBridge]
    exact ENNReal.ofReal_ne_top
  · rw [hEntropyBridge, ENNReal.toReal_ofReal htrace_nonneg, htrace_eq]

end QuantumTheory
