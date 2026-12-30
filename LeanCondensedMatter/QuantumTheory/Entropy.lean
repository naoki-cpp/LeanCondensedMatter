import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.Compact
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-!
# Von Neumann entropy

The canonical entropy is `ENNReal`-valued because a density operator can have infinite entropy even
when it is trace-class. The bounded entropy operator `-ρ log ρ` is also provided; using its finite
trace requires the additional hypothesis that this entropy operator is trace-class. Diagonal-state
formulas derive this hypothesis from summability and use the same spectral entropy bridge.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded entropy operator obtained by applying `x ↦ -x log x` to a density operator. -/
noncomputable def entropyOp (ρ : DensityOperator H) : H →L[ℂ] H :=
  cfc Real.negMulLog ρ.op

/-- The entropy operator acts on an eigenvector by applying `Real.negMulLog` to its eigenvalue. -/
theorem entropyOp_apply_eigenvector (ρ : DensityOperator H) {v : H} {c : ℝ}
    (hv : (ρ.op : H →ₗ[ℂ] H) v = (c : ℂ) • v) :
    entropyOp ρ v = (Real.negMulLog c : ℂ) • v := by
  simpa [entropyOp] using
    (cfc_apply_eigenvector (T := ρ.op) ρ.pos.isSelfAdjoint hv
      (f := Real.negMulLog) Real.continuous_negMulLog)

/-- The entropy operator of a density operator is compact. -/
theorem entropyOp_isCompact (ρ : DensityOperator H) :
    IsCompactOperator (entropyOp ρ : H →L[ℂ] H) := by
  rw [entropyOp]
  exact isCompactOperator_cfc_of_zero ρ.pos.isSelfAdjoint ρ.isTraceClass.isCompact
    Real.continuous_negMulLog (by simp)

/-- The entropy operator is self-adjoint. -/
theorem entropyOp_isSelfAdjoint (ρ : DensityOperator H) :
    IsSelfAdjoint (entropyOp ρ) := by
  rw [entropyOp]
  exact cfc_predicate _ _

/-- The transformed eigenvalues sum to the lossless real trace of the entropy operator. -/
theorem hasSum_negMulLog_eigenvalues (ρ : DensityOperator H)
    (htrace : IsTraceClass (entropyOp ρ)) :
    HasSum (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => Real.negMulLog a.1.1)
      (htrace.realTrace (entropyOp_isSelfAdjoint ρ)) := by
  obtain ⟨u, b, hb⟩ := exists_diagonal_hilbertBasis_hasSum_iff
    ρ.isTraceClass.isCompact ρ.isSelfAdjoint (entropyOp_isSelfAdjoint ρ)
    Real.negMulLog (by simp) (fun _ _ hv => entropyOp_apply_eigenvector ρ hv)
  exact (hb _).mp (htrace.hasSum_realTrace (entropyOp_isSelfAdjoint ρ) b)

/-- The von Neumann entropy of a density operator, allowing the value `∞`. -/
noncomputable def vonNeumannEntropy (ρ : DensityOperator H) : ENNReal :=
  ∑' a : EigenvectorIndex ρ.isTraceClass.isCompact, ENNReal.ofReal (Real.negMulLog a.1.1)

/-- The extended entropy is the embedded real sum whenever the entropy series converges. -/
private theorem vonNeumannEntropy_eq_ofReal_tsum (ρ : DensityOperator H)
    (hsum : Summable (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => Real.negMulLog a.1.1)) :
    vonNeumannEntropy ρ =
      ENNReal.ofReal (∑' a : EigenvectorIndex ρ.isTraceClass.isCompact, Real.negMulLog a.1.1) :=
  (ENNReal.ofReal_tsum_of_nonneg
    (fun a => Real.negMulLog_nonneg (eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos a)
      (le_hasSum ρ.hasSum_eigenvalues_eq_one a (fun j _ => eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos j)))
    hsum).symm

theorem vonNeumannEntropy_ne_top_of_summable (ρ : DensityOperator H)
    (hsum : Summable (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => Real.negMulLog a.1.1)) :
    vonNeumannEntropy ρ ≠ ⊤ := by
  rw [vonNeumannEntropy_eq_ofReal_tsum ρ hsum]
  exact ENNReal.ofReal_ne_top

/-- Entropy is finite with real value the entropy `tsum` whenever that sum converges. -/
theorem vonNeumannEntropy_ne_top_and_toReal_eq_tsum (ρ : DensityOperator H)
    (hsum : Summable (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => Real.negMulLog a.1.1)) :
    have _hne := vonNeumannEntropy_ne_top_of_summable ρ hsum
    vonNeumannEntropy ρ ≠ ⊤ ∧
      (vonNeumannEntropy ρ).toReal = ∑' a : EigenvectorIndex ρ.isTraceClass.isCompact, Real.negMulLog a.1.1 := by
  intro hne
  rw [vonNeumannEntropy_eq_ofReal_tsum ρ hsum]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tsum_nonneg fun a =>
    Real.negMulLog_nonneg (eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos a)
      (le_hasSum ρ.hasSum_eigenvalues_eq_one a (fun j _ => eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos j)))⟩

/-- When the entropy operator is trace-class, entropy is the embedding of its lossless real trace. -/
theorem vonNeumannEntropy_eq_ofReal_entropyOp_realTrace (ρ : DensityOperator H)
    (htrace : IsTraceClass (entropyOp ρ)) :
    vonNeumannEntropy ρ =
      ENNReal.ofReal (htrace.realTrace (entropyOp_isSelfAdjoint ρ)) := by
  have hs := hasSum_negMulLog_eigenvalues ρ htrace
  rw [vonNeumannEntropy_eq_ofReal_tsum ρ hs.summable, hs.tsum_eq]

/-! ## Diagonal-state formula -/

/-- A convergent diagonal Shannon-entropy series gives finite von Neumann entropy for a diagonal density operator. -/
theorem DensityOperator.vonNeumannEntropy_ne_top_of_hasSum_diagonal
    {ι : Type*} (ρ : DensityOperator H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) {S : ℝ}
    (hsum : HasSum (fun i => Real.negMulLog (w i)) S) :
    vonNeumannEntropy ρ ≠ ⊤ := by
    have hdiag (i : ι) : entropyOp ρ (b i) = (Real.negMulLog (w i) : ℂ) • b i :=
      entropyOp_apply_eigenvector ρ (happly i)
    have htrace : IsTraceClass (entropyOp ρ) :=
      (isTraceClass_iff_summable_diagonal_weights b _ hdiag).2 (by
        simpa using hsum.summable.norm)
    exact vonNeumannEntropy_ne_top_of_summable ρ
      (hasSum_negMulLog_eigenvalues ρ htrace).summable

/-- A convergent diagonal Shannon-entropy series gives finite von Neumann entropy with
the same real value. Trace-classness of the entropy operator is derived internally. -/
theorem DensityOperator.vonNeumannEntropy_ne_top_and_toReal_eq_of_hasSum_diagonal
    {ι : Type*} (ρ : DensityOperator H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) {S : ℝ}
    (hsum : HasSum (fun i => Real.negMulLog (w i)) S) :
    have hdiag (i : ι) : entropyOp ρ (b i) = (Real.negMulLog (w i) : ℂ) • b i :=
      entropyOp_apply_eigenvector ρ (happly i)
    have htrace : IsTraceClass (entropyOp ρ) :=
      (isTraceClass_iff_summable_diagonal_weights b _ hdiag).2 (by
        simpa using hsum.summable.norm)
    have _hne := vonNeumannEntropy_ne_top_of_summable ρ
      (hasSum_negMulLog_eigenvalues ρ htrace).summable
    vonNeumannEntropy ρ ≠ ⊤ ∧ (vonNeumannEntropy ρ).toReal = S := by
  intro hdiag htrace hne
  have hs := hasSum_negMulLog_eigenvalues ρ htrace
  have htrace_eq := (htrace.hasSum_diagonal_weights (entropyOp_isSelfAdjoint ρ) b _ hdiag).unique hsum
  simpa only [hs.tsum_eq, htrace_eq] using
    vonNeumannEntropy_ne_top_and_toReal_eq_tsum ρ hs.summable

/-! ## Finite-dimensional specialization -/

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- The canonical von Neumann entropy is finite in finite dimensions. -/
theorem DensityOperator.vonNeumannEntropy_ne_top (ρ : DensityOperator H) :
    vonNeumannEntropy ρ ≠ ⊤ := by
  exact vonNeumannEntropy_ne_top_of_summable ρ
    (hasSum_negMulLog_eigenvalues ρ (isTraceClass_of_finiteDimensional (entropyOp ρ))).summable

/-- In finite dimensions, the real value of the canonical entropy is the eigenvalue sum. -/
theorem DensityOperator.vonNeumannEntropy_toReal_eq_tsum (ρ : DensityOperator H) :
    have _hs := (hasSum_negMulLog_eigenvalues ρ (isTraceClass_of_finiteDimensional (entropyOp ρ))).summable
    (vonNeumannEntropy ρ).toReal =
      ∑' a : EigenvectorIndex ρ.isTraceClass.isCompact, Real.negMulLog a.1.1 := by
  intro hs
  exact (vonNeumannEntropy_ne_top_and_toReal_eq_tsum ρ hs).2

end FiniteDimensional

end QuantumTheory
