import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.OperatorAlgebra.Conjugation.AdjointConjugation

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Taking the adjoint preserves trace-class membership. -/
theorem IsTraceClass.adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (ContinuousLinearMap.adjoint T) := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  apply (isTraceClass_iff_exists_hilbertSchmidt_factorization
    (T := ContinuousLinearMap.adjoint T)).mpr
  refine ⟨B, A, hB, hA, ?_⟩
  simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint] using congrArg star hfactor

/-- Right composition by a bounded operator preserves trace-class membership. -/
theorem IsTraceClass.comp_right {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (W : H →L[ℂ] H) :
    IsTraceClass (T * W) := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  apply (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T * W)).mpr
  refine ⟨A, B * W, hA, isHilbertSchmidt_comp_right hB W, ?_⟩
  rw [← mul_assoc, hfactor]

/-- Left composition by a bounded operator preserves trace-class membership. -/
theorem IsTraceClass.comp_left (W : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClass T) :
    IsTraceClass (W * T) := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star] using
    (hT.adjoint.comp_right (ContinuousLinearMap.adjoint W)).adjoint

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

/-- Trace-class bounded endomorphisms form a complex submodule. -/
def traceClassSubmodule : Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsTraceClass T}
  zero_mem' := by
    change IsTraceClass (0 : H →L[ℂ] H)
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    apply (isTraceClass_iff_isTraceClassWrt d (0 : H →L[ℂ] H)).mpr
    rw [IsTraceClassWrt]
    simpa only [CFC.abs_zero] using
      (summable_zero.congr fun i =>
        (diagonalExpectationValue_zero
          (show IsSelfAdjoint (0 : H →L[ℂ] H) by simp) (d i)).symm)
  add_mem' := by
    intro T R hT hR
    change IsTraceClass T at hT
    change IsTraceClass R at hR
    change IsTraceClass (T + R)
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    obtain ⟨U, -, hUright, hUnorm⟩ := exists_leftPolarFactor (T + R)
    have hTsum := (hT.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d).1
    have hRsum := (hR.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d).1
    have hsum : Summable (fun i => ‖inner ℂ (U (d i)) ((T + R) (d i))‖) := by
      refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hTsum.add hRsum)
      simpa only [add_apply, inner_add_right] using
        norm_add_le (inner ℂ (U (d i)) (T (d i))) (inner ℂ (U (d i)) (R (d i)))
    apply (isTraceClass_iff_isTraceClassWrt d (T + R)).mpr
    rw [IsTraceClassWrt]
    exact hsum.congr fun i =>
      (diagonalExpectationValue_abs_eq_norm_inner_left_of_polar U hUright (d i)).symm
  smul_mem' := by
    intro c T hT
    change IsTraceClass T at hT
    change IsTraceClass (c • T)
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    apply (isTraceClass_iff_isTraceClassWrt d (c • T)).mpr
    rw [IsTraceClassWrt]
    have hsum := (isTraceClass_iff_isTraceClassWrt d T).mp hT
    rw [IsTraceClassWrt] at hsum
    exact (hsum.mul_left ‖c‖).congr fun i => (diagonalExpectationValue_abs_smul c T (d i)).symm

/-- The canonical trace is a complex-linear functional on the trace-class submodule. -/
noncomputable def traceClassTrace : traceClassSubmodule (H := H) →ₗ[ℂ] ℂ where
  toFun T := (show IsTraceClass (T : H →L[ℂ] H) from T.property).trace
  map_add' A B := by
    let hA : IsTraceClass (A : H →L[ℂ] H) := A.property
    let hB : IsTraceClass (B : H →L[ℂ] H) := B.property
    let hAB : IsTraceClass ((A : H →L[ℂ] H) + (B : H →L[ℂ] H)) := (A + B).property
    change hAB.trace = hA.trace + hB.trace
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    apply (hAB.hasSum_trace d).unique
    simpa only [add_apply, inner_add_right] using (hA.hasSum_trace d).add (hB.hasSum_trace d)
  map_smul' c A := by
    let hA : IsTraceClass (A : H →L[ℂ] H) := A.property
    let hCA : IsTraceClass (c • (A : H →L[ℂ] H)) := (c • A).property
    change hCA.trace = c * hA.trace
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    apply (hCA.hasSum_trace d).unique
    simpa only [smul_apply, inner_smul_right] using (hA.hasSum_trace d).mul_left c

namespace IsTraceClass

/-- The trace of the adjoint is the complex conjugate of the trace. -/
theorem trace_adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.adjoint.trace = star hT.trace := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [← (hT.adjoint.hasSum_trace d).tsum_eq, ← (hT.hasSum_trace d).tsum_eq]
  change (∑' i, inner ℂ (d i) (T.adjoint (d i))) =
    starRingEnd ℂ (∑' i, inner ℂ (d i) (T (d i)))
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- If `T` is trace class and `W` is bounded, then `Tr(TW) = Tr(WT)`. -/
theorem trace_comp_comm {T : H →L[ℂ] H} (hT : IsTraceClass T) (W : H →L[ℂ] H) :
    (hT.comp_right W).trace = (hT.comp_left W).trace := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  obtain ⟨ι, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have hfactorRight :
      ContinuousLinearMap.adjoint A * (B * W) = T * W := by
    rw [← mul_assoc, hfactor]
  have hAdjAW :
      ContinuousLinearMap.adjoint (A * ContinuousLinearMap.adjoint W) =
        W * ContinuousLinearMap.adjoint A := by
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star]
  have hfactorLeft :
      ContinuousLinearMap.adjoint (A * ContinuousLinearMap.adjoint W) * B = W * T := by
    rw [hAdjAW, mul_assoc, hfactor]
  calc
    (hT.comp_right W).trace = innerHS d A (B * W) :=
      by
        rw [← ((hT.comp_right W).hasSum_trace d).tsum_eq]
        simp only [innerHS, ← hfactorRight, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_right]
    _ = innerHS d (A * ContinuousLinearMap.adjoint W) B :=
      innerHS_comp_right d hA hB W
    _ = (hT.comp_left W).trace :=
      by
        rw [← ((hT.comp_left W).hasSum_trace d).tsum_eq]
        simp only [innerHS, ← hfactorLeft, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_right]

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
  let S : H →L[ℂ] H := CFC.sqrt A
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSS : star S * S = A := by
    rw [hS.star_eq]
    exact CFC.sqrt_mul_sqrt_self A (nonneg_iff_isPositive.mpr hA)
  have hpos : (ContinuousLinearMap.adjointConjugate S T).IsPositive := by
    change (S ∘SL T ∘SL ContinuousLinearMap.adjoint S).IsPositive
    exact hTpos.conj_adjoint S
  have htrace : (hT.comp_right A).trace = (hT.adjointConjugate S).trace := by
    calc
      _ = ((hT.comp_right (star S)).comp_right S).trace := by
        apply IsTraceClass.trace_congr
        rw [mul_assoc, hSS]
      _ = ((hT.comp_right (star S)).comp_left S).trace :=
        (hT.comp_right (star S)).trace_comp_comm S
      _ = _ := by
        apply IsTraceClass.trace_congr
        simp only [ContinuousLinearMap.adjointConjugate, mul_assoc]
  rw [htrace, ← (hT.adjointConjugate S).coe_realTrace hpos.isSelfAdjoint,
    ← (hT.adjointConjugate S).traceNorm_eq_realTrace hpos]
  exact Complex.nonneg_iff.mpr ⟨by simpa using (hT.adjointConjugate S).traceNorm_nonneg, by simp⟩

end IsTraceClass


/-! ## Trace-norm operations -/

namespace IsTraceClass

/-- The zero operator has trace norm zero. -/
@[simp]
theorem traceNorm_zero :
    ((traceClassSubmodule (H := H)).zero_mem : IsTraceClass (0 : H →L[ℂ] H)).traceNorm = 0 := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [← (((traceClassSubmodule (H := H)).zero_mem : IsTraceClass (0 : H →L[ℂ] H)).hasSum_abs_diagonalExpectationValue d).tsum_eq]
  simp_rw [CFC.abs_zero, diagonalExpectationValue_zero]
  simp

/-- Scalar multiplication scales the trace norm by the scalar norm. -/
theorem traceNorm_smul {T : H →L[ℂ] H} (hT : IsTraceClass T) (c : ℂ) :
    ((traceClassSubmodule (H := H)).smul_mem c hT : IsTraceClass (c • T)).traceNorm = ‖c‖ * hT.traceNorm := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  apply (((traceClassSubmodule (H := H)).smul_mem c hT : IsTraceClass (c • T)).hasSum_abs_diagonalExpectationValue d).unique
  simpa only [diagonalExpectationValue_abs_smul] using
    (hT.hasSum_abs_diagonalExpectationValue d).mul_left ‖c‖

private theorem traceNorm_adjoint_le {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.adjoint.traceNorm ≤ hT.traceNorm := by
  obtain ⟨A, B, hA, hB, hfactor, hAnorm, hBnorm⟩ :=
    hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
  have hfactorAdj :
      ContinuousLinearMap.adjoint B * A = ContinuousLinearMap.adjoint T := by
    simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] using congrArg star hfactor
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
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hT.adjoint.adjoint
  have hrev' : hTT.traceNorm ≤ hT.adjoint.traceNorm := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hrev
  exact hrev'

/-- Right multiplication by a bounded operator scales the trace norm by at most its
operator norm. -/
theorem traceNorm_comp_right_le
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (W : H →L[ℂ] H) :
    (hT.comp_right W).traceNorm ≤ ‖W‖ * hT.traceNorm := by
  obtain ⟨A, B, hA, hB, hfactor, hAnorm, hBnorm⟩ :=
    hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
  have hBW := isHilbertSchmidt_comp_right hB W
  have hf : ContinuousLinearMap.adjoint A * (B * W) = T * W := by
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
    ((traceClassSubmodule (H := H)).add_mem hT hR : IsTraceClass (T + R)).traceNorm ≤ hT.traceNorm + hR.traceNorm := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  obtain ⟨U, -, hUright, hUnorm⟩ := exists_leftPolarFactor (T + R)
  have hTpair := hT.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d
  have hRpair := hR.summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d
  have hrhsSum := hTpair.1.add hRpair.1
  have hpoint_le (i : w) :
      ‖inner ℂ (U (d i)) ((T + R) (d i))‖ ≤
        ‖inner ℂ (U (d i)) (T (d i))‖ +
          ‖inner ℂ (U (d i)) (R (d i))‖ := by
    simpa [add_apply, inner_add_right] using
      norm_add_le (inner ℂ (U (d i)) (T (d i)))
        (inner ℂ (U (d i)) (R (d i)))
  have hsum := (((traceClassSubmodule (H := H)).add_mem hT hR : IsTraceClass (T + R)).summable_norm_inner_left_and_tsum_le_traceNorm U hUnorm d).1
  rw [((traceClassSubmodule (H := H)).add_mem hT hR : IsTraceClass (T + R)).traceNorm_eq_tsum_norm_inner_left_of_polar U hUright d]
  calc
    (∑' i, ‖inner ℂ (U (d i)) ((T + R) (d i))‖) ≤
        ∑' i, (‖inner ℂ (U (d i)) (T (d i))‖ +
          ‖inner ℂ (U (d i)) (R (d i))‖) :=
      hsum.tsum_le_tsum hpoint_le hrhsSum
    _ = (∑' i, ‖inner ℂ (U (d i)) (T (d i))‖) +
        ∑' i, ‖inner ℂ (U (d i)) (R (d i))‖ :=
      hTpair.1.tsum_add hRpair.1
    _ ≤ hT.traceNorm + hR.traceNorm := add_le_add hTpair.2 hRpair.2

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
  let L : (H →L[ℂ] H) →ₗ[ℂ] traceClassSubmodule (H := H) :=
    { toFun := fun A => ⟨T * A, hT.comp_right A⟩
      map_add' := fun A B => Subtype.ext (mul_add T A B)
      map_smul' := fun c A => by
        apply Subtype.ext
        change T * (c • A) = c • (T * A)
        rw [mul_smul_comm] }
  (traceClassTrace.comp L).mkContinuous hT.traceNorm (fun A => by
    change ‖(hT.comp_right A).trace‖ ≤ hT.traceNorm * ‖A‖
    simpa only [mul_comm] using hT.norm_trace_comp_right_le A)

end IsTraceClass

end ContinuousLinearMap
