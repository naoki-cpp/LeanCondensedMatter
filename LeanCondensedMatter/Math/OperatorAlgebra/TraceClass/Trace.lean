import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.General
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.HilbertSchmidt
import LeanCondensedMatter.Math.OperatorAlgebra.Polar
import Mathlib.Analysis.InnerProductSpace.Trace
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis

set_option linter.style.header false

/-!
# Factorization, trace, and positivity of trace-class operators

A bounded operator is trace class exactly when it factors as `A† B` with Hilbert--Schmidt
factors. The sharp factorization attains the trace norm and yields compactness. The canonical
complex trace is the basis-independent diagonal sum; factorization supplies absolute convergence
and basis independence. The real trace, positivity, positive diagonal and rank-one examples, and finite-dimensional
trace formulas are derived here.
-/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A Hilbert–Schmidt factorization controls absolute diagonal pairings against a contraction,
without presupposing trace-class membership. -/
theorem summable_norm_inner_left_and_tsum_le_of_factorization
    {T A B : H →L[ℂ] H} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (hfactor : star A * B = T)
    (W : H →L[ℂ] H) (hW : ‖W‖ ≤ 1) {ι : Type*} (d : HilbertBasis ι ℂ H) :
    Summable (fun i => ‖inner ℂ (W (d i)) (T (d i))‖) ∧
      ∑' i, ‖inner ℂ (W (d i)) (T (d i))‖ ≤
        Real.sqrt hA.normSq * Real.sqrt hB.normSq := by
  have hAW : IsHilbertSchmidt (A * W) := isHilbertSchmidt_comp_right hA W
  simp_rw [← hfactor, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hpair := summable_norm_inner_and_tsum_le_of_hasSum_norm_sq (𝕜 := ℂ)
    (hAW.hasSum_norm_sq_apply d) (hB.hasSum_norm_sq_apply d)
  exact ⟨hpair.1, hpair.2.trans
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (hA.normSq_comp_right_le_of_norm_le_one W hW))
      (Real.sqrt_nonneg _))⟩

namespace IsTraceClass

/-- The absolute diagonal pairing with a polar factor sums to the trace norm
in every Hilbert basis. -/
theorem hasSum_norm_inner_left_of_polar {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (U : H →L[ℂ] H)
    (hU : star U * T = CFC.abs T)
    {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => ‖inner ℂ (U (d i)) (T (d i))‖) hT.traceNorm :=
  (hT.hasSum_abs_diagonalExpectationValue d).congr_fun fun i =>
    (diagonalExpectationValue_abs_eq_norm_inner_left_of_polar U hU (d i)).symm

/-- For any Hilbert--Schmidt factorization `T = A† B`, the trace norm is bounded by the product
of the Hilbert--Schmidt norms. -/
theorem traceNorm_le_sqrt_normSq_mul_of_factorization
    {T A B : H →L[ℂ] H} (hT : IsTraceClass T)
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (hfactor : star A * B = T) :
    hT.traceNorm ≤ Real.sqrt hA.normSq * Real.sqrt hB.normSq := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  obtain ⟨U, -, -, hUright, hUnorm, -, -⟩ := exists_polarPartialIsometry T
  rw [← (hT.hasSum_norm_inner_left_of_polar U hUright d).tsum_eq]
  exact (summable_norm_inner_left_and_tsum_le_of_factorization hA hB hfactor U hUnorm d).2

/-- Every trace-class operator admits a Hilbert--Schmidt factorization whose two squared
Hilbert--Schmidt norms equal the trace norm. -/
theorem exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
    {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ∃ A B : H →L[ℂ] H, ∃ hA : IsHilbertSchmidt A, ∃ hB : IsHilbertSchmidt B,
      star A * B = T ∧
      hA.normSq = hT.traceNorm ∧ hB.normSq = hT.traceNorm := by
  obtain ⟨U, -, hUleft, -, hUnorm, -, -⟩ := exists_polarPartialIsometry T
  let S : H →L[ℂ] H := CFC.sqrt (CFC.abs T)
  have hS : IsHilbertSchmidt S := hT
  have hSself : IsSelfAdjoint S := (CFC.sqrt_nonneg (CFC.abs T)).isSelfAdjoint
  have hSS : S * S = CFC.abs T :=
    CFC.sqrt_mul_sqrt_self (CFC.abs T) (CFC.abs_nonneg T)
  let A : H →L[ℂ] H := S * star U
  have hA : IsHilbertSchmidt A :=
    isHilbertSchmidt_comp_right hS (star U)
  have hAdjA : star A = U * S := by
    simp only [A, star_mul, star_star, hSself.star_eq]
  have hfactor : star A * S = T := by
    rw [hAdjA, mul_assoc, hSS, hUleft]
  have hSnorm : hS.normSq = hT.traceNorm := rfl
  have hAdjUnorm : ‖star U‖ ≤ 1 := by
    rw [norm_star]
    exact hUnorm
  have hAnorm_le : hA.normSq ≤ hT.traceNorm := by
    simpa only [hSnorm] using
      hS.normSq_comp_right_le_of_norm_le_one (star U) hAdjUnorm
  have hlower := hT.traceNorm_le_sqrt_normSq_mul_of_factorization hA hS hfactor
  have hmean : Real.sqrt hA.normSq * Real.sqrt hS.normSq ≤
      (hA.normSq + hS.normSq) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt hA.normSq - Real.sqrt hS.normSq),
      Real.sq_sqrt hA.normSq_nonneg, Real.sq_sqrt hS.normSq_nonneg]
  have hAnorm : hA.normSq = hT.traceNorm := by linarith [hlower.trans hmean]
  exact ⟨A, S, hA, hS, hfactor, hAnorm, hSnorm⟩

end IsTraceClass

/-- A bounded operator is trace class exactly when it admits a factorization `A† B` with
Hilbert--Schmidt factors. -/
theorem isTraceClass_iff_exists_hilbertSchmidt_factorization {T : H →L[ℂ] H} :
    IsTraceClass T ↔
      ∃ A B : H →L[ℂ] H,
        IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ star A * B = T := by
  constructor
  · intro hT
    obtain ⟨A, B, hA, hB, hfactor, -, -⟩ :=
      hT.exists_hilbertSchmidt_factorization_normSq_eq_traceNorm
    exact ⟨A, B, hA, hB, hfactor⟩
  · rintro ⟨A, B, hA, hB, hfactor⟩
    obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
    obtain ⟨U, -, -, hUright, hUnorm, -, -⟩ := exists_polarPartialIsometry T
    have hsum :=
      (summable_norm_inner_left_and_tsum_le_of_factorization hA hB hfactor U hUnorm d).1
    apply (isTraceClass_iff_isTraceClassWrt d T).mpr
    rw [IsTraceClassWrt]
    exact hsum.congr fun i =>
      (diagonalExpectationValue_abs_eq_norm_inner_left_of_polar U hUright (d i)).symm

/-- Taking the adjoint preserves trace-class membership. -/
theorem IsTraceClass.adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (star T) := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  apply (isTraceClass_iff_exists_hilbertSchmidt_factorization
    (T := star T)).mpr
  refine ⟨B, A, hB, hA, ?_⟩
  simpa only [star_mul, star_star] using congrArg star hfactor

namespace IsTraceClass

/-- Every trace-class operator is compact. -/
theorem isCompact {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsCompactOperator T := by
  obtain ⟨A, B, -, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  rw [← hfactor]
  change IsCompactOperator
    (⇑(star A) ∘ ⇑B)
  exact hB.isCompact.clm_comp (star A)


end IsTraceClass

/-! ## Basis-independent trace -/

namespace IsTraceClass

/-- The basis-independent complex trace of a trace-class operator. -/
noncomputable def trace {T : H →L[ℂ] H} (hT : IsTraceClass T) : ℂ :=
  let w : Set H := Classical.choose hT
  let hw : ∃ d : HilbertBasis w ℂ H,
      IsHilbertSchmidtWrt d (CFC.sqrt (CFC.abs T)) := Classical.choose_spec hT
  let d : HilbertBasis w ℂ H := Classical.choose hw
  ∑' i, inner ℂ (d i) (T (d i))

/-- The absolutely convergent diagonal series sums to the trace in every Hilbert basis. -/
theorem hasSum_trace {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => inner ℂ (d i) (T (d i))) hT.trace := by
  obtain ⟨A, B, hA, hB, hfactor⟩ :=
    (isTraceClass_iff_exists_hilbertSchmidt_factorization (T := T)).mp hT
  have heq : hT.trace = ∑' i, inner ℂ (d i) (T (d i)) := by
    unfold trace
    simp_rw [← hfactor, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact innerHS_eq_of_isHilbertSchmidt _ d hA hB
  rw [heq]
  exact (Summable.of_norm (by simpa only [id_apply] using
    (summable_norm_inner_left_and_tsum_le_of_factorization hA hB hfactor
      (ContinuousLinearMap.id ℂ H) norm_id_le d).1)).hasSum

/-- The trace of a rank-one operator is the inner product of its defining vectors. -/
theorem trace_rankOne {x y : H}
    (hT : IsTraceClass (InnerProductSpace.rankOne ℂ x y)) :
    hT.trace = inner ℂ y x := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [← (hT.hasSum_trace d).tsum_eq]
  simpa only [InnerProductSpace.rankOne_apply, inner_smul_right] using
    d.tsum_inner_mul_inner y x

/-- The canonical trace depends only on the underlying operator, not on the supplied
trace-class witnesses. -/
theorem trace_congr {T R : H →L[ℂ] H}
    (hT : IsTraceClass T) (hR : IsTraceClass R) (h : T = R) :
    hT.trace = hR.trace := by
  subst R
  rfl

/-- The trace of the adjoint is the complex conjugate of the trace. -/
theorem trace_adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.adjoint.trace = star hT.trace := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [← (hT.adjoint.hasSum_trace d).tsum_eq, ← (hT.hasSum_trace d).tsum_eq]
  change (∑' i, inner ℂ (d i) (star T (d i))) =
    starRingEnd ℂ (∑' i, inner ℂ (d i) (T (d i)))
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- The trace of a self-adjoint trace-class operator has zero imaginary part. -/
theorem trace_im_eq_zero_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    hT.trace.im = 0 :=
  (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    (hT.trace_adjoint.symm.trans (hT.adjoint.trace_congr hT hself.star_eq))

/-- The lossless real trace of a self-adjoint trace-class operator. -/
noncomputable def realTrace {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) : ℝ :=
  Complex.selfAdjointEquiv ⟨hT.trace,
    (Complex.im_eq_zero_iff_isSelfAdjoint _).mp
      (hT.trace_im_eq_zero_of_isSelfAdjoint hself)⟩

/-- Coercing the lossless real trace back to `ℂ` recovers the canonical complex trace. -/
@[simp]
theorem coe_realTrace {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    (hT.realTrace hself : ℂ) = hT.trace := by
  exact Complex.coe_selfAdjointEquiv _

/-- The lossless real diagonal series of a self-adjoint trace-class operator sums to its real
trace in every Hilbert basis. -/
theorem hasSum_realTrace {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T)
    {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => diagonalExpectationValue T hself (d i)) (hT.realTrace hself) := by
  have hcomplex :
      HasSum (fun i => ((diagonalExpectationValue T hself (d i) : ℝ) : ℂ))
        hT.trace := by
    exact HasSum.congr_fun (hT.hasSum_trace d) fun i =>
      coe_diagonalExpectationValue_right T hself (d i)
  rw [← hT.coe_realTrace hself] at hcomplex
  exact Complex.hasSum_ofReal.mp hcomplex

end IsTraceClass

/-- A rank-one operator is trace class, with no equality or normalization of its
defining vectors. Factor it through the one-dimensional span of its left vector. -/
theorem isTraceClass_rankOne (x y : H) : IsTraceClass (InnerProductSpace.rankOne ℂ x y) := by
  let z := (inner ℂ x x)⁻¹ • x
  refine isTraceClass_iff_exists_hilbertSchmidt_factorization.mpr
    ⟨InnerProductSpace.rankOne ℂ x x, InnerProductSpace.rankOne ℂ z y,
      isHilbertSchmidt_rankOne x x, isHilbertSchmidt_rankOne z y, ?_⟩
  rw [star_eq_adjoint, InnerProductSpace.adjoint_rankOne, mul_def,
    InnerProductSpace.rankOne_comp_rankOne]
  by_cases hx : x = 0
  · subst x
    ext w
    simp
  · rw [show inner ℂ x z = 1 by
      simp only [z, inner_smul_right, inv_mul_cancel₀ (inner_self_ne_zero.mpr hx)], one_smul]

/-! ## Positive trace-class operators -/

namespace IsTraceClass

/-- The trace norm of a positive trace-class operator equals its lossless real trace. -/
theorem traceNorm_eq_realTrace {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hpos : T.IsPositive) :
    hT.traceNorm = hT.realTrace hpos.isSelfAdjoint := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  exact (hT.hasSum_diagonalExpectationValue_eq_traceNorm hpos d).unique
    (hT.hasSum_realTrace hpos.isSelfAdjoint d)

/-- A nonzero positive trace-class operator has strictly positive lossless real trace. -/
theorem realTrace_pos {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hpos : T.IsPositive) (hne : T ≠ 0) :
    0 < hT.realTrace hpos.isSelfAdjoint := by
  rw [← hT.traceNorm_eq_realTrace hpos]
  have habs : CFC.abs T = T :=
    CFC.abs_of_nonneg T (nonneg_iff_isPositive.mpr hpos)
  have hsne : CFC.sqrt (CFC.abs T) ≠ 0 := by
    intro hz
    have hsq := CFC.sqrt_mul_sqrt_self (CFC.abs T) (CFC.abs_nonneg T)
    rw [hz, zero_mul, habs] at hsq
    exact hne hsq.symm
  exact IsHilbertSchmidt.normSq_pos hT hsne

end IsTraceClass

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- Every bounded operator on a finite-dimensional Hilbert space is trace class. -/
theorem isTraceClass_of_finiteDimensional (T : H →L[ℂ] H) : IsTraceClass T := by
  apply (isTraceClass_iff_isTraceClassWrt
    (stdOrthonormalBasis ℂ H).toHilbertBasis T).2
  exact Summable.of_finite

/-- In finite dimensions, the canonical trace agrees with the ordinary linear-map trace. -/
theorem IsTraceClass.trace_eq_linearMap_trace {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    hT.trace = LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) := by
  rw [← (hT.hasSum_trace (stdOrthonormalBasis ℂ H).toHilbertBasis).tsum_eq, tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  exact (LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)).symm

end FiniteDimensional

end ContinuousLinearMap

