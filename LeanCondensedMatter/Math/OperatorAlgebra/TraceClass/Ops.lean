import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Trace
import LeanCondensedMatter.Math.OperatorAlgebra.Polar
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation

set_option linter.style.header false

/-!
# Operations on general trace-class operators

Trace-class membership is closed under the standard linear and bounded-composition operations.
The canonical complex trace is linear under the corresponding additive and scalar operations,
and cyclic when one factor is trace class and the other is bounded.
Bounded adjoint conjugation preserves trace-class membership; if `U† U = 1`, it preserves
trace without requiring surjectivity of `U`.
The trace norm satisfies the corresponding scalar and adjoint identities, bounded-composition
estimates, triangle inequality, and bound on the modulus of the complex trace.
-/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left composition by a bounded operator preserves trace-class membership. -/
theorem IsTraceClass.comp_left (W : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClass T) : IsTraceClass (W * T) :=
  (traceClassIdeal H).smul_mem W hT

variable [CompleteSpace H]

/-- Right composition by a bounded operator preserves trace-class membership. -/
theorem IsTraceClass.comp_right {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (W : H →L[ℂ] H) : IsTraceClass (T * W) :=
  (TraceClass.mulRight W (TraceClass.ofOperator T hT)).isTraceClass

/-- If `W` is a contraction, the absolute diagonal pairing with a trace-class operator is bounded
by the trace norm. -/
private theorem IsTraceClass.summable_norm_inner_left_and_tsum_le_traceNorm
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (W : H →L[ℂ] H) (hW : ‖W‖ ≤ 1)
    {ι : Type*} (d : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖inner ℂ (W (d i)) (T (d i))‖) ∧
      ∑' i, ‖inner ℂ (W (d i)) (T (d i))‖ ≤ hT.traceNorm := by
  obtain ⟨A, B, hA, hB, hfactor, hAnorm, hBnorm⟩ :=
    hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
  have hpair := summable_norm_inner_left_and_tsum_le_of_factorization hA hB hfactor W hW d
  refine ⟨hpair.1, hpair.2.trans_eq ?_⟩
  rw [hAnorm, hBnorm, ← pow_two, Real.sq_sqrt hT.traceNorm_nonneg]

/-- Additivity of the trace on its trace-class domain. -/
theorem IsTraceClass.trace_add {T R : H →L[ℂ] H} (hT : IsTraceClass T) (hR : IsTraceClass R) :
    (hT.add hR).trace = hT.trace + hR.trace :=
  map_add (TraceClass.trace (H := H)) (TraceClass.ofOperator T hT) (TraceClass.ofOperator R hR)

namespace IsTraceClass

/-- If `T` is trace class and `W` is bounded, then `Tr(TW) = Tr(WT)`. -/
theorem trace_comp_comm {T : H →L[ℂ] H} (hT : IsTraceClass T) (W : H →L[ℂ] H) :
    (hT.comp_right W).trace = (hT.comp_left W).trace :=
  TraceClass.trace_mulRight W (TraceClass.ofOperator T hT)

/-- Cyclic trace pairing with a trace-class middle factor and two bounded factors. -/
theorem trace_comp_left_right {T : H →L[ℂ] H} (hT : IsTraceClass T) (L R : H →L[ℂ] H) :
    ((hT.comp_left L).comp_right R).trace = (hT.comp_right (R * L)).trace := by
  simpa only [mul_assoc] using ((hT.comp_right R).trace_comp_comm L).symm

/-! ## Adjoint-conjugation closure and trace invariance -/

/-- Bounded adjoint conjugation preserves trace-class membership. -/
theorem adjointConjugate {T : H →L[ℂ] H} (hT : IsTraceClass T) (U : H →L[ℂ] H) :
    IsTraceClass (ContinuousLinearMap.adjointConjugate U T) := by
  simpa [ContinuousLinearMap.adjointConjugate, mul_assoc] using
    (hT.comp_left U).comp_right (star U)

/-- If `U† U = 1`, then `Tr(U T U†) = Tr(T)` for every trace-class `T`. -/
theorem trace_adjointConjugate {T : H →L[ℂ] H} (hT : IsTraceClass T) (U : H →L[ℂ] H)
    (hleft : star U * U = 1) :
    (hT.adjointConjugate U).trace = hT.trace := by
  simpa only [ContinuousLinearMap.adjointConjugate, ← mul_assoc, hleft, one_mul] using
    (hT.comp_left U).trace_comp_comm (star U)

open scoped ComplexOrder in
/-- The trace of the product of two positive operators is nonnegative when one is trace class. -/
theorem trace_comp_right_nonneg {T A : H →L[ℂ] H} (hT : IsTraceClass T)
    (hTpos : T.IsPositive) (hA : A.IsPositive) : 0 ≤ (hT.comp_right A).trace := by
  rw [hT.trace_comp_comm A]
  exact TraceClass.trace_smul_nonneg (nonneg_iff_isPositive.mpr hA)
      (T := TraceClass.ofOperator T hT) (nonneg_iff_isPositive.mpr hTpos)

end IsTraceClass


/-! ## Trace-norm operations -/

namespace IsTraceClass

/-- The zero operator has trace norm zero. -/
@[simp]
theorem traceNorm_zero :
    ((traceClassIdeal H).zero_mem : IsTraceClass (0 : H →L[ℂ] H)).traceNorm = 0 := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [← (((traceClassIdeal H).zero_mem : IsTraceClass (0 : H →L[ℂ] H)).hasSum_abs_diagonalExpectationValue d).tsum_eq]
  simp_rw [CFC.abs_zero, diagonalExpectationValue_zero]
  simp

/-- Scalar multiplication scales the trace norm by the scalar norm. -/
theorem traceNorm_smul {T : H →L[ℂ] H} (hT : IsTraceClass T) (c : ℂ) :
    (((traceClassIdeal H).restrictScalars ℂ).smul_mem c hT : IsTraceClass (c • T)).traceNorm = ‖c‖ * hT.traceNorm := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  apply ((((traceClassIdeal H).restrictScalars ℂ).smul_mem c hT : IsTraceClass (c • T)).hasSum_abs_diagonalExpectationValue d).unique
  simpa only [diagonalExpectationValue_abs_smul] using
    (hT.hasSum_abs_diagonalExpectationValue d).mul_left ‖c‖

private theorem traceNorm_adjoint_le {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.adjoint.traceNorm ≤ hT.traceNorm := by
  obtain ⟨A, B, hA, hB, hfactor, hAnorm, hBnorm⟩ :=
    hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
  have hfactorAdj : star B * A = star T := by
    simpa only [star_mul, star_star] using congrArg star hfactor
  have hbound :=
    hT.adjoint.traceNorm_le_sqrt_normSq_mul_of_factorization hB hA hfactorAdj
  calc
    hT.adjoint.traceNorm ≤ Real.sqrt hB.normSq * Real.sqrt hA.normSq := hbound
    _ = hT.traceNorm := by
      rw [hAnorm, hBnorm, ← pow_two, Real.sq_sqrt hT.traceNorm_nonneg]

/-- Taking the adjoint preserves the trace norm. -/
theorem traceNorm_adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.adjoint.traceNorm = hT.traceNorm := by
  apply le_antisymm (traceNorm_adjoint_le hT)
  have hrev := traceNorm_adjoint_le hT.adjoint
  have hTT : IsTraceClass T := by
    simpa only [star_star] using hT.adjoint.adjoint
  have hrev' : hTT.traceNorm ≤ hT.adjoint.traceNorm := by
    simpa only [star_star] using hrev
  exact hrev'

/-- Right multiplication by a bounded operator scales the trace norm by at most its
operator norm. -/
theorem traceNorm_comp_right_le
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (W : H →L[ℂ] H) :
    (hT.comp_right W).traceNorm ≤ ‖W‖ * hT.traceNorm := by
  obtain ⟨A, B, hA, hB, hfactor, hAnorm, hBnorm⟩ :=
    hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
  have hBW := isHilbertSchmidt_comp_right hB W
  have hf : star A * (B * W) = T * W := by
    rw [← mul_assoc, hfactor]
  have hbound : hBW.normSq ≤ ‖W‖ ^ 2 * hT.traceNorm := by
    simpa only [hBnorm] using hB.normSq_comp_right_le W
  calc
    (hT.comp_right W).traceNorm ≤ Real.sqrt hA.normSq * Real.sqrt hBW.normSq :=
      (hT.comp_right W).traceNorm_le_sqrt_normSq_mul_of_factorization hA hBW hf
    _ ≤ Real.sqrt hT.traceNorm * Real.sqrt (‖W‖ ^ 2 * hT.traceNorm) := by
      rw [hAnorm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
    _ = ‖W‖ * hT.traceNorm := by
      rw [mul_comm (Real.sqrt hT.traceNorm), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg W), mul_assoc, ← pow_two,
        Real.sq_sqrt hT.traceNorm_nonneg]

/-- The trace norm satisfies the triangle inequality. -/
theorem traceNorm_add_le {T R : H →L[ℂ] H} (hT : IsTraceClass T) (hR : IsTraceClass R) :
    (hT.add hR : IsTraceClass (T + R)).traceNorm ≤ hT.traceNorm + hR.traceNorm := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  obtain ⟨U, -, hUright, hUnorm⟩ := exists_leftPolarFactor (T + R)
  have hTpair := hT.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d
  have hRpair := hR.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d
  have hTR : IsTraceClass (T + R) :=
    hT.add hR
  have hpoint_le (i : w) :
      ‖inner ℂ (U (d i)) ((T + R) (d i))‖ ≤
        ‖inner ℂ (U (d i)) (T (d i))‖ +
          ‖inner ℂ (U (d i)) (R (d i))‖ := by
    simpa only [add_apply, inner_add_right] using
      norm_add_le (inner ℂ (U (d i)) (T (d i)))
        (inner ℂ (U (d i)) (R (d i)))
  exact (hasSum_le hpoint_le (hTR.hasSum_norm_inner_left_of_polar U hUright d)
    (hTpair.1.hasSum.add hRpair.1.hasSum)).trans (add_le_add hTpair.2 hRpair.2)

/-- The trace norm dominates the modulus of the trace. -/
theorem norm_trace_le_traceNorm {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ‖hT.trace‖ ≤ hT.traceNorm := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have hpair := hT.summable_norm_inner_left_and_tsum_le_traceNorm
    (ContinuousLinearMap.id ℂ H) ContinuousLinearMap.norm_id_le d
  rw [← (hT.hasSum_trace d).tsum_eq]
  exact (norm_tsum_le_tsum_norm (hT.hasSum_trace d).summable.norm).trans (by
    simpa using hpair.2)

/-- Trace-ideal duality bound for the product of a trace-class and a bounded operator. -/
theorem norm_trace_comp_right_le {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (W : H →L[ℂ] H) : ‖(hT.comp_right W).trace‖ ≤ ‖W‖ * hT.traceNorm :=
  (hT.comp_right W).norm_trace_le_traceNorm.trans (hT.traceNorm_comp_right_le W)

/-- Trace pairing with a trace-class operator is a continuous linear functional on bounded operators. -/
noncomputable def tracePairing {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  let L : (H →L[ℂ] H) →ₗ[ℂ] TraceClass H :=
    { toFun := fun A => TraceClass.mulRight A (TraceClass.ofOperator T hT)
      map_add' := fun A B => by
        apply TraceClass.toOperator_injective
        change T * (A + B) = T * A + T * B
        exact mul_add T A B
      map_smul' := fun c A => by
        apply TraceClass.toOperator_injective
        change T * (c • A) = c • (T * A)
        rw [mul_smul_comm] }
  (TraceClass.trace.comp L).mkContinuous hT.traceNorm (fun A => by
    change ‖(hT.comp_right A).trace‖ ≤ hT.traceNorm * ‖A‖
    simpa only [mul_comm] using hT.norm_trace_comp_right_le A)

end IsTraceClass

end ContinuousLinearMap
