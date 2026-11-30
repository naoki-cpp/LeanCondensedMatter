import LeanCondensedMatter.Analysis.Operator.TraceClass.Spectral
import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import LeanCondensedMatter.QuantumTheory.DensityOperator.Pure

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

private theorem trace_comp_right_norm_le
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ‖(ρ.isTraceClass.comp_right A).trace‖ ≤ ‖A‖ := by
  simpa only [ρ.traceNorm_eq_one, mul_one] using
    ρ.isTraceClass.norm_trace_comp_right_le A

/-- The normalized complex expectation functional associated with a density operator.
Its canonical value on `A` is the general trace-class trace `Tr(ρA)`. -/
noncomputable def DensityOperator.expectation (ρ : DensityOperator H) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  IsBoundedLinearMap.toContinuousLinearMap
    (fun A : H →L[ℂ] H => (ρ.isTraceClass.comp_right A).trace)
    { map_add := fun A B => by
        simpa only [mul_add] using
          (ρ.isTraceClass.comp_right A).trace_add (ρ.isTraceClass.comp_right B)
      map_smul := fun c A => by
        simpa only [smul_eq_mul, mul_smul_comm] using
          (ρ.isTraceClass.comp_right A).trace_smul c
      bound := ⟨1, zero_lt_one, fun A => by simpa using trace_comp_right_norm_le ρ A⟩ }

/-- The canonical expectation is the general trace-class trace `Tr(ρA)`. -/
theorem DensityOperator.expectation_apply (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.expectation A = (ρ.isTraceClass.comp_right A).trace :=
  rfl

/-- A scalar intertwining relation with the density operator yields the corresponding
expectation rotation by cyclicity of the trace. No Gibbs or ladder-operator assumptions are needed. -/
theorem DensityOperator.expectation_comp_rotate_of_intertwine
    (ρ : DensityOperator H) (C A : H →L[ℂ] H) (q : ℂ)
    (hcomm : ρ.op.comp C = q • (C.comp ρ.op)) :
    ρ.expectation (C.comp A) = q * ρ.expectation (A.comp C) := by
  change ρ.op * C = q • (C * ρ.op) at hcomm
  rw [DensityOperator.expectation_apply, DensityOperator.expectation_apply]
  calc
    _ = (((ρ.isTraceClass.comp_right A).comp_left C).smul q).trace := by
      apply IsTraceClass.trace_congr
      change ρ.op * (C * A) = q • (C * (ρ.op * A))
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc]
    _ = q * ((ρ.isTraceClass.comp_right A).comp_left C).trace :=
      ((ρ.isTraceClass.comp_right A).comp_left C).trace_smul q
    _ = _ := by
      simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using
        congrArg (fun z : ℂ => q * z) ((ρ.isTraceClass.comp_right A).trace_comp_comm C).symm

/-- The spectral series of a bounded operator sums to its density-state expectation. -/
theorem DensityOperator.hasSum_expectation_term (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    HasSum (fun a : EigenvectorIndex ρ.op => (a.1.1 : ℂ) *
      (inner ℂ (eigenvectorFamily ρ.spectralTraceClass.compact a)
        (A (eigenvectorFamily ρ.spectralTraceClass.compact a)) : ℂ)) (ρ.expectation A) := by
  rw [ρ.expectation_apply]
  exact ρ.isTraceClass.hasSum_trace_comp_right_eigenvector ρ.isSelfAdjoint A

/-- The canonical trace expectation has the usual spectral eigenvalue expansion. -/
theorem DensityOperator.expectation_eq_spectral_tsum
    (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.expectation A =
      ∑' a : EigenvectorIndex ρ.op, (a.1.1 : ℂ) *
        (inner ℂ (eigenvectorFamily ρ.spectralTraceClass.compact a)
          (A (eigenvectorFamily ρ.spectralTraceClass.compact a)) : ℂ) :=
  (ρ.hasSum_expectation_term A).tsum_eq.symm

/-- The rank-one density expectation of any bounded operator is its vector
matrix element. Self-adjointness of the operator is not required. -/
theorem DensityOperator.expectation_pure
    (ψ : ↥(Metric.sphere (0 : H) 1)) (A : H →L[ℂ] H) :
    (pure ψ).expectation A = inner ℂ ψ.1 (A ψ.1) := by
  have hproduct : (pure ψ).op * A =
      InnerProductSpace.rankOne ℂ ψ.1 (ContinuousLinearMap.adjoint A ψ.1) := by
    change (InnerProductSpace.rankOne ℂ ψ.1 ψ.1).comp A = _
    rw [InnerProductSpace.rankOne_comp]
  have htrace : IsTraceClass
      (InnerProductSpace.rankOne ℂ ψ.1 (ContinuousLinearMap.adjoint A ψ.1)) := by
    rw [← hproduct]
    exact (pure ψ).isTraceClass.comp_right A
  rw [DensityOperator.expectation_apply,
    IsTraceClass.trace_congr ((pure ψ).isTraceClass.comp_right A) htrace hproduct,
    htrace.trace_rankOne]
  exact ContinuousLinearMap.adjoint_inner_left A ψ.1 ψ.1

/-- Expectations are contractive in the operator norm. -/
theorem DensityOperator.norm_expectation_le (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ‖ρ.expectation A‖ ≤ ‖A‖ :=
  trace_comp_right_norm_le ρ A

/-- The expectation of the identity operator is one. -/
@[simp]
theorem DensityOperator.expectation_id (ρ : DensityOperator H) :
    ρ.expectation (ContinuousLinearMap.id ℂ H) = 1 := by
  rw [ρ.expectation_apply]
  calc
    (ρ.isTraceClass.comp_right (ContinuousLinearMap.id ℂ H)).trace =
        ρ.isTraceClass.trace := by
      apply IsTraceClass.trace_congr
      ext x
      rw [mul_apply_eq_comp, ContinuousLinearMap.id_apply]
    _ = 1 := ρ.trace_eq_one

/-- Density expectations respect adjoints. -/
theorem DensityOperator.expectation_star (ρ : DensityOperator H) (A : H →L[ℂ] H) :
    ρ.expectation (star A) = star (ρ.expectation A) := by
  rw [ρ.expectation_apply, ρ.expectation_apply, ← (ρ.isTraceClass.comp_right A).trace_adjoint,
    ρ.isTraceClass.trace_comp_comm (star A)]
  apply IsTraceClass.trace_congr
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, ρ.isSelfAdjoint.star_eq]

/-- The expectation of a symmetric bounded observable is self-adjoint. -/
theorem DensityOperator.expectation_isSelfAdjoint_of_isSymmetric
    (ρ : DensityOperator H) {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    IsSelfAdjoint (ρ.expectation A) := by
  rw [isSelfAdjoint_iff, ← ρ.expectation_star,
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA).star_eq]

/-- The expectation functional sends positive bounded observables to nonnegative complex scalars. -/
theorem DensityOperator.expectation_nonneg_of_isPositive
    (ρ : DensityOperator H) {A : H →L[ℂ] H} (hA : A.IsPositive) :
    0 ≤ ρ.expectation A :=
  ρ.isTraceClass.trace_comp_right_nonneg ρ.pos hA

/-- The spectral diagonal series has the real value of the proved-real trace expectation. -/
theorem DensityOperator.hasSum_real_expectation (ρ : DensityOperator H) (A : Observable H) :
    HasSum (fun a : EigenvectorIndex ρ.op =>
      a.1.1 * diagonalExpectationValue A.1 A.2
        (eigenvectorFamily ρ.spectralTraceClass.compact a))
      (Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩) := by
  exact ρ.isTraceClass.hasSum_real_trace_comp_right_eigenvector ρ.isSelfAdjoint A.1 A.2
    (by simpa only [DensityOperator.expectation_apply] using
      (Complex.coe_selfAdjointEquiv
        ⟨ρ.expectation A.1, ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩).symm)

/-- Schrödinger and Heisenberg trace pairings agree for every unitary. -/
theorem DensityOperator.expectation_unitaryConjugate (ρ : DensityOperator H)
    (U : unitary (H →L[ℂ] H)) (A : H →L[ℂ] H) :
    (ρ.unitaryConjugate U).expectation A =
      ρ.expectation (star (U : H →L[ℂ] H) * A * (U : H →L[ℂ] H)) := by
  rw [DensityOperator.expectation_apply, DensityOperator.expectation_apply]
  simpa only [DensityOperator.unitaryConjugate, ContinuousLinearMap.adjointConjugate,
    mul_assoc] using
    (((ρ.isTraceClass.comp_right (star (U : H →L[ℂ] H))).comp_right A).trace_comp_comm
      (U : H →L[ℂ] H)).symm

/-- A density operator fixed by a unitary conjugation has invariant expectations. -/
theorem DensityOperator.expectation_conjStarAlgEquiv_of_fixed
    (ρ : DensityOperator H) (W : H ≃ₗᵢ[ℂ] H)
    (hρ : W.conjStarAlgEquiv ρ.op = ρ.op) (A : H →L[ℂ] H) :
    ρ.expectation (W.conjStarAlgEquiv A) = ρ.expectation A := by
  let V := W.toContinuousLinearEquiv.toContinuousLinearMap
  let V' := W.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hconj (B : H →L[ℂ] H) : W.conjStarAlgEquiv B = V * B * V' := by
    ext x
    simp [V, V', LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, mul_apply_eq_comp]
  have hv : V' * V = 1 := by
    ext x
    simp [V, V', mul_apply_eq_comp]
  have hT : V * (ρ.op * A) * V' = ρ.op * W.conjStarAlgEquiv A := by
    rw [← hconj, map_mul, hρ]
  rw [ρ.expectation_apply, ρ.expectation_apply]
  calc
    _ = (((ρ.isTraceClass.comp_right A).comp_left V).comp_right V').trace :=
      IsTraceClass.trace_congr _ _ hT.symm
    _ = (((ρ.isTraceClass.comp_right A).comp_left V).comp_left V').trace :=
      ((ρ.isTraceClass.comp_right A).comp_left V).trace_comp_comm V'
    _ = _ := by
      apply IsTraceClass.trace_congr
      rw [← mul_assoc, hv, one_mul]

end QuantumTheory
