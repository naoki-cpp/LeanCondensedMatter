import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.AbsoluteValue
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

set_option linter.style.header false

/-!
# General trace-class membership and trace norm

This module uses Physlib's trace-class membership for bounded operators on a complete complex Hilbert
space. For a Hilbert basis `d`, `IsTraceClassWrt d T` means that the nonnegative diagonal
series of the canonical operator absolute value `CFC.abs T = |T|` is summable.

Basis independence is reduced to the existing Hilbert--Schmidt basis-independence theorem by
identifying the diagonal of `|T|` with the squared basis norms of `CFC.sqrt (CFC.abs T)`.
The same identification gives the canonical trace norm as the Hilbert--Schmidt norm square
and its basis formulas, including the positive-operator and polar-factor formulas.
-/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace-class membership with respect to a Hilbert basis: the diagonal series of `|T|` is
summable. -/
def IsTraceClassWrt {ι : Type*} (d : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : Prop :=
  Summable (fun i =>
    diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint (d i))

/-- Trace-class membership is equivalent to summability of the diagonal of `|T|` in any chosen
Hilbert basis. -/
theorem isTraceClass_iff_isTraceClassWrt {ι : Type*} (d : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) :
    IsTraceClass T ↔ IsTraceClassWrt d T := by
  rw [IsTraceClass.iff_summable_abs d, IsTraceClassWrt]
  simp only [← coe_diagonalExpectationValue_right (CFC.abs T)
    (CFC.abs_nonneg T).isSelfAdjoint, Complex.summable_ofReal]

/-- Physlib's trace-class criterion is equivalent to the Hilbert–Schmidt criterion for
the square root of the absolute value. -/
theorem isTraceClass_iff_isHilbertSchmidt_sqrt_abs (T : H →L[ℂ] H) :
    IsTraceClass T ↔ IsHilbertSchmidt (CFC.sqrt (CFC.abs T)) := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  rw [isTraceClass_iff_isTraceClassWrt d T,
    isHilbertSchmidt_iff_isHilbertSchmidtWrt d (CFC.sqrt (CFC.abs T))]
  simp only [IsTraceClassWrt, IsHilbertSchmidtWrt,
    diagonalExpectationValue_eq_norm_sq_sqrt (CFC.abs T) (CFC.abs_nonneg T)]

/-- A bounded operator diagonal in a Hilbert basis is trace class exactly when its
complex diagonal weights are absolutely summable. -/
theorem isTraceClass_iff_summable_diagonal_weights {T : H →L[ℂ] H}
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → ℂ)
    (hdiag : ∀ i, T (b i) = w i • b i) :
    IsTraceClass T ↔ Summable (fun i => ‖w i‖) := by
  rw [isTraceClass_iff_isTraceClassWrt b T, IsTraceClassWrt]
  simp only [b.diagonalExpectationValue_abs_of_diagonal w hdiag]

/-! ## Trace norm -/

namespace IsTraceClass

/-- The trace norm of a trace-class operator. -/
noncomputable def traceNorm {T : H →L[ℂ] H} (hT : IsTraceClass T) : ℝ :=
  IsHilbertSchmidt.normSq ((isTraceClass_iff_isHilbertSchmidt_sqrt_abs T).mp hT)

/-- The diagonal series of `|T|` sums to the trace norm in every Hilbert basis. -/
theorem hasSum_abs_diagonalExpectationValue {T : H →L[ℂ] H}
    (hT : IsTraceClass T) {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => diagonalExpectationValue (CFC.abs T)
      (CFC.abs_nonneg T).isSelfAdjoint (d i)) hT.traceNorm := by
  simpa only [traceNorm, diagonalExpectationValue_eq_norm_sq_sqrt (CFC.abs T) (CFC.abs_nonneg T)] using
    IsHilbertSchmidt.hasSum_norm_sq_apply
      ((isTraceClass_iff_isHilbertSchmidt_sqrt_abs T).mp hT) d

/-- The absolute diagonal weights sum to the trace norm. -/
theorem hasSum_norm_diagonal_weights {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → ℂ)
    (hdiag : ∀ i, T (b i) = w i • b i) :
    HasSum (fun i => ‖w i‖) hT.traceNorm := by
  simpa only [b.diagonalExpectationValue_abs_of_diagonal w hdiag] using
    hT.hasSum_abs_diagonalExpectationValue b

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    0 ≤ hT.traceNorm :=
  IsHilbertSchmidt.normSq_nonneg ((isTraceClass_iff_isHilbertSchmidt_sqrt_abs T).mp hT)

/-- For a positive trace-class operator, the diagonal expectation values in every Hilbert basis
sum to the trace norm. -/
theorem hasSum_diagonalExpectationValue_eq_traceNorm {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hpos : T.IsPositive) {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => diagonalExpectationValue T hpos.isSelfAdjoint (d i)) hT.traceNorm := by
  have habs : CFC.abs T = T := CFC.abs_of_nonneg T (nonneg_iff_isPositive.mpr hpos)
  simpa only [habs] using hT.hasSum_abs_diagonalExpectationValue d

/-- For a positive trace-class operator, the diagonal sum over any orthonormal family is bounded
by the trace norm. -/
theorem sum_diagonalExpectationValue_le_traceNorm {T : H →L[ℂ] H}
    (hT : IsTraceClass T) (hpos : T.IsPositive) {ι : Type*} {d : ι → H}
    (hd : Orthonormal ℂ d) :
    Summable (fun i => diagonalExpectationValue T hpos.isSelfAdjoint (d i)) ∧
      ∑' i, diagonalExpectationValue T hpos.isSelfAdjoint (d i) ≤ hT.traceNorm := by
  obtain ⟨w, b, e, he_inj, hbe⟩ := hd.exists_hilbertBasis_extension_injective
  have htr := hT.hasSum_diagonalExpectationValue_eq_traceNorm hpos b
  have hfsum : Summable (fun i => diagonalExpectationValue T hpos.isSelfAdjoint (b (e i))) :=
    htr.summable.comp_injective he_inj
  have hle := hasSum_le_inj e he_inj
    (fun j _ => diagonalExpectationValue_nonneg T hpos (b j))
    (fun _ => le_rfl) hfsum.hasSum htr
  have hpoint (i : ι) :
      diagonalExpectationValue T hpos.isSelfAdjoint (b (e i)) =
        diagonalExpectationValue T hpos.isSelfAdjoint (d i) := by rw [hbe]
  refine ⟨hfsum.congr hpoint, ?_⟩
  rwa [tsum_congr hpoint] at hle

/-- If a positive operator has strictly positive diagonal value on every unit vector, an
orthonormal family can saturate its trace norm only when its span has trivial orthogonal
complement. -/
theorem orthogonal_span_eq_bot_of_sum_diagonalExpectationValue_eq_traceNorm
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (hTpos : T.IsPositive)
    {ι : Type*} {d : ι → H} (hd : Orthonormal ℂ d)
    (hdiag_pos : ∀ v : H, ‖v‖ = 1 →
      0 < diagonalExpectationValue T hTpos.isSelfAdjoint v)
    (heq : ∑' i, diagonalExpectationValue T hTpos.isSelfAdjoint (d i) =
      hT.traceNorm) :
    (Submodule.span ℂ (Set.range d))ᗮ = ⊥ := by
  classical
  obtain ⟨w, b, e, he_inj, hbe⟩ := hd.exists_hilbertBasis_extension_injective
  set g : w → ℝ := fun j =>
    diagonalExpectationValue T hTpos.isSelfAdjoint (b j) with hg_def
  have htr : HasSum g (hT.traceNorm) :=
    hT.hasSum_diagonalExpectationValue_eq_traceNorm hTpos b
  have hgnonneg : ∀ j : w, 0 ≤ g j := fun j => by
    simpa [g] using diagonalExpectationValue_nonneg T hTpos (b j)
  have hge : ∀ i, g (e i) = diagonalExpectationValue T hTpos.isSelfAdjoint (d i) :=
    fun i => by simp only [g, hbe]
  have heqg : ∑' i, g (e i) = hT.traceNorm := by
    calc
      ∑' i, g (e i) =
          ∑' i, diagonalExpectationValue T hTpos.isSelfAdjoint (d i) :=
        tsum_congr hge
      _ = hT.traceNorm := heq
  have hrestricted : HasSum (fun i => g (e i)) hT.traceNorm := by
    rw [← heqg]
    exact (htr.summable.comp_injective he_inj).hasSum
  have hext : HasSum (Function.extend e (fun i => g (e i)) 0) hT.traceNorm :=
    (hasSum_extend_zero he_inj).mpr hrestricted
  have hle : Function.extend e (fun i => g (e i)) 0 ≤ g := by
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [he_inj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj]
      exact hgnonneg j
  have he_surj : Function.Surjective e := by
    intro j
    by_contra hj
    have hjrange : j ∉ Set.range e := hj
    have hlt : Function.extend e (fun i => g (e i)) 0 j < g j := by
      rw [Function.extend_apply' _ _ _ hjrange]
      exact hdiag_pos (b j) (b.orthonormal.1 j)
    exact (lt_irrefl hT.traceNorm) (hasSum_lt hle hlt hext htr)
  have hrange : Set.range (⇑b) = Set.range d := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := he_surj j
      exact ⟨i, (hbe i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, hbe i⟩
  rw [← hrange, ← Submodule.orthogonal_closure, b.dense_span,
    Submodule.top_orthogonal_eq_bot]

end IsTraceClass

end ContinuousLinearMap
