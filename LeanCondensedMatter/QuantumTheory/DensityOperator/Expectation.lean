import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import LeanCondensedMatter.QuantumTheory.DensityOperator.Pure
import LeanCondensedMatter.Math.FunctionalAnalysis.NormalizedFunctional

/-!
# Expectations of bounded operators

A density operator defines a normalized continuous complex-linear functional on bounded operators.
The canonical definition is the general trace-class trace `Tr(ρA)`. The spectral eigenvalue
expansion is derived as a representation theorem.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized trace pairing of a density operator. -/
noncomputable def DensityOperator.expectation (ρ : DensityOperator H) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  ρ.isTraceClass.tracePairing

/-- The canonical expectation is the general trace-class trace `Tr(ρA)`. -/
theorem DensityOperator.expectation_apply (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.expectation A = (ρ.isTraceClass.comp_right A).trace :=
  rfl

/-- A scalar intertwining relation with the density operator yields the corresponding
expectation rotation by cyclicity of the trace. No Gibbs or ladder-operator assumptions are needed. -/
theorem DensityOperator.expectation_comp_rotate_of_intertwine
    (ρ : DensityOperator H) (C A : H →L[ℂ] H) (q : ℂ)
    (hcomm : ρ.op * C = q • (C * ρ.op)) :
    ρ.expectation (C * A) = q * ρ.expectation (A * C) := by
  rw [DensityOperator.expectation_apply, DensityOperator.expectation_apply]
  let X : traceClassSubmodule (H := H) :=
    ⟨C * (ρ.op * A), (ρ.isTraceClass.comp_right A).comp_left C⟩
  calc
    _ = traceClassTrace (q • X) := by
      change traceClassTrace (⟨ρ.op * (C * A), ρ.isTraceClass.comp_right (C * A)⟩ :
        traceClassSubmodule (H := H)) = traceClassTrace (q • X)
      apply congrArg (traceClassTrace (H := H))
      apply Subtype.ext
      change ρ.op * (C * A) = q • (C * (ρ.op * A))
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc]
    _ = q * ((ρ.isTraceClass.comp_right A).comp_left C).trace :=
      map_smul (traceClassTrace (H := H)) q X
    _ = _ := by
      simpa only [mul_assoc] using
        congrArg (fun z : ℂ => q * z) ((ρ.isTraceClass.comp_right A).trace_comp_comm C).symm

/-- The spectral series of a bounded operator sums to its density-state expectation. -/
theorem DensityOperator.hasSum_expectation_term (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    HasSum (fun a : EigenvectorIndex ρ.op => (a.1.1 : ℂ) *
      (inner ℂ (eigenvectorFamily ρ.isTraceClass.isCompact a)
        (A (eigenvectorFamily ρ.isTraceClass.isCompact a)) : ℂ)) (ρ.expectation A) := by
  rw [ρ.expectation_apply]
  exact ρ.isTraceClass.hasSum_trace_comp_right_eigenvector ρ.isSelfAdjoint A

/-- The rank-one density expectation of any bounded operator is its vector
matrix element. Self-adjointness of the operator is not required. -/
theorem DensityOperator.expectation_pure
    (ψ : ↥(Metric.sphere (0 : H) 1)) (A : H →L[ℂ] H) :
    (pure ψ).expectation A = inner ℂ ψ.1 (A ψ.1) := by
  have hproduct : (pure ψ).op * A =
      InnerProductSpace.rankOne ℂ ψ.1 (star A ψ.1) := by
    change (InnerProductSpace.rankOne ℂ ψ.1 ψ.1).comp A = _
    rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.star_eq_adjoint]
  have htrace : IsTraceClass
      (InnerProductSpace.rankOne ℂ ψ.1 (star A ψ.1)) := by
    rw [← hproduct]
    exact (pure ψ).isTraceClass.comp_right A
  rw [DensityOperator.expectation_apply,
    IsTraceClass.trace_congr ((pure ψ).isTraceClass.comp_right A) htrace hproduct,
    htrace.trace_rankOne]
  exact ContinuousLinearMap.adjoint_inner_left A ψ.1 ψ.1

/-- Expectations are contractive in the operator norm. -/
theorem DensityOperator.norm_expectation_le (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ‖ρ.expectation A‖ ≤ ‖A‖ := by
  rw [ρ.expectation_apply]
  simpa only [ρ.traceNorm_eq_one, mul_one] using ρ.isTraceClass.norm_trace_comp_right_le A

/-- The expectation of the identity operator is one. -/
@[simp]
theorem DensityOperator.expectation_id (ρ : DensityOperator H) :
    ρ.expectation (ContinuousLinearMap.id ℂ H) = 1 := by
  rw [ρ.expectation_apply]
  rw [← ρ.trace_eq_one]
  apply IsTraceClass.trace_congr
  exact mul_one ρ.op

/-- Density expectations respect adjoints. -/
theorem DensityOperator.expectation_star (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.expectation (star A) = star (ρ.expectation A) := by
  rw [ρ.expectation_apply, ρ.expectation_apply, ← (ρ.isTraceClass.comp_right A).trace_adjoint,
    ρ.isTraceClass.trace_comp_comm (star A)]
  apply IsTraceClass.trace_congr
  simp only [star_mul, ρ.isSelfAdjoint.star_eq]

/-- The expectation of a symmetric bounded observable is self-adjoint. -/
theorem DensityOperator.expectation_isSelfAdjoint_of_isSymmetric
    (ρ : DensityOperator H) {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    IsSelfAdjoint (ρ.expectation A) := by
  rw [isSelfAdjoint_iff, ← ρ.expectation_star,
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA).star_eq]

/-- The density-state trace expectation of a bounded observable, transported losslessly to ℝ. -/
def DensityOperator.realExpectation (ρ : DensityOperator H) (A : Observable H) : ℝ :=
  Complex.selfAdjointEquiv
    ⟨ρ.expectation A.1, ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩

/-- Embedding the real expectation into ℂ recovers the original complex trace exactly. -/
@[simp]
theorem DensityOperator.coe_realExpectation (ρ : DensityOperator H) (A : Observable H) :
    (ρ.realExpectation A : ℂ) = ρ.expectation A.1 :=
  Complex.coe_selfAdjointEquiv _

/-- The expectation functional sends positive bounded observables to nonnegative complex scalars. -/
theorem DensityOperator.expectation_nonneg_of_isPositive
    (ρ : DensityOperator H) {A : H →L[ℂ] H} (hA : A.IsPositive) :
    0 ≤ ρ.expectation A :=
  ρ.isTraceClass.trace_comp_right_nonneg ρ.pos hA

/-- The spectral diagonal series has the real value of the proved-real trace expectation. -/
theorem DensityOperator.hasSum_real_expectation (ρ : DensityOperator H) (A : Observable H) :
    HasSum (fun a : EigenvectorIndex ρ.op =>
      a.1.1 * diagonalExpectationValue A.1 A.2
        (eigenvectorFamily ρ.isTraceClass.isCompact a))
      (ρ.realExpectation A) := by
  apply Complex.hasSum_ofReal.mp
  simpa only [DensityOperator.coe_realExpectation, Complex.ofReal_mul, coe_diagonalExpectationValue_right] using
    ρ.hasSum_expectation_term A.1

/-- Schrödinger and Heisenberg trace pairings agree for every unitary. -/
theorem DensityOperator.expectation_unitaryConjugate (ρ : DensityOperator H)
    (U : unitary (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    (ρ.unitaryConjugate U).expectation A =
      ρ.expectation (star (U : H →L[ℂ] H) * A * (U : H →L[ℂ] H)) := by
  rw [DensityOperator.expectation_apply, DensityOperator.expectation_apply]
  simpa only [DensityOperator.unitaryConjugate, ContinuousLinearMap.adjointConjugate,
    mul_assoc] using
    ρ.isTraceClass.trace_comp_left_right (U : H →L[ℂ] H) (star (U : H →L[ℂ] H) * A)

/-- A density operator fixed by a unitary conjugation has invariant expectations. -/
theorem DensityOperator.expectation_conjStarAlgEquiv_of_fixed
    (ρ : DensityOperator H) (W : H ≃ₗᵢ[ℂ] H)
    (hρ : W.conjStarAlgEquiv ρ.op = ρ.op) (A : H →L[ℂ] H) :
    ρ.expectation (W.conjStarAlgEquiv A) = ρ.expectation A := by
  have hconj (B : H →L[ℂ] H) :
      adjointConjugate (W : H →L[ℂ] H) B = W.conjStarAlgEquiv B := by
    rw [adjointConjugate, star_eq_adjoint, W.adjoint_eq_symm]
    rfl
  rw [ρ.expectation_apply, ρ.expectation_apply]
  calc
    _ = ((ρ.isTraceClass.comp_right A).adjointConjugate (W : H →L[ℂ] H)).trace := by
      apply IsTraceClass.trace_congr
      rw [hconj, map_mul, hρ]
    _ = _ := (ρ.isTraceClass.comp_right A).trace_adjointConjugate (W : H →L[ℂ] H)
      (Unitary.mem_iff.mp (Unitary.linearIsometryEquiv.symm W).property).1

/-- The normalized functional associated with the density operator's trace expectation. -/
noncomputable def DensityOperator.toNormalizedFunctional
    (ρ : DensityOperator H) : NormalizedFunctional (H →L[ℂ] H) where
  toContinuousLinearMap := ρ.expectation
  map_one := by
    change ρ.expectation (ContinuousLinearMap.id ℂ H) = 1
    exact ρ.expectation_id

@[simp]
theorem DensityOperator.toNormalizedFunctional_apply
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.toNormalizedFunctional A = ρ.expectation A :=
  rfl

end QuantumTheory
