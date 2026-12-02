import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import Mathlib.Analysis.InnerProductSpace.StarOrder
import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.Analysis.Operator.TraceClass.Spectral
import LeanCondensedMatter.QuantumTheory.Postulates
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Density operators

The canonical mixed-state model is a positive trace-class operator of trace one. Compactness,
self-adjointness, and spectral summability are derived from positivity and general trace-class
membership. Nonzero positive trace-class operators are normalized by their lossless real trace.
The definition is dimension-independent; finite-dimensional matrix-trace results are
specializations provided in `QuantumTheory/FiniteDimensional`.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [simp] DensityOperator.trace_eq_one

/-- Density operators are determined by their underlying bounded operators; all remaining fields
are proof data. -/
@[ext]
theorem DensityOperator.ext {ρ σ : DensityOperator H} (h : ρ.op = σ.op) : ρ = σ := by
  cases ρ with
  | mk op hpos htrace hnorm =>
    cases σ with
    | mk op' hpos' htrace' hnorm' =>
      cases h
      rfl

/-- A density operator's underlying operator is symmetric. -/
theorem DensityOperator.isSymmetric (ρ : DensityOperator H) : (ρ.op : H →ₗ[ℂ] H).IsSymmetric :=
  ρ.pos.isSelfAdjoint.isSymmetric

/-- A density operator's underlying operator is self-adjoint. -/
theorem DensityOperator.isSelfAdjoint (ρ : DensityOperator H) : IsSelfAdjoint ρ.op :=
  ρ.pos.isSelfAdjoint

/-- The lossless real trace of a density operator is one. -/
@[simp]
theorem DensityOperator.realTrace_op_eq_one (ρ : DensityOperator H) :
    ρ.isTraceClass.realTrace ρ.isSelfAdjoint = 1 := by
  apply Complex.ofReal_injective
  rw [ρ.isTraceClass.coe_realTrace ρ.isSelfAdjoint]
  simpa using ρ.trace_eq_one

/-- The real spectral representation of a density operator's trace is one. -/
@[simp]
theorem DensityOperator.spectralTrace_op_eq_one (ρ : DensityOperator H) :
    spectralTrace ρ.op = 1 :=
  (ρ.isTraceClass.realTrace_eq_spectralTrace ρ.isSelfAdjoint).symm.trans ρ.realTrace_op_eq_one

/-- The general trace norm of a density operator is one. -/
@[simp]
theorem DensityOperator.traceNorm_eq_one (ρ : DensityOperator H) :
    ρ.isTraceClass.traceNorm = 1 :=
  (ρ.isTraceClass.traceNorm_eq_realTrace ρ.pos).trans ρ.realTrace_op_eq_one

/-- The nonzero spectral eigenvalues of a density operator sum to one. -/
theorem DensityOperator.hasSum_eigenvalues_eq_one (ρ : DensityOperator H) :
    HasSum (fun a : EigenvectorIndex ρ.op => a.1.1) 1 := by
  have hsummable : Summable (fun a : EigenvectorIndex ρ.op => a.1.1) :=
    (ρ.isTraceClass.hasSummableRealEigenvalues ρ.isSelfAdjoint).congr
      (fun a => abs_of_nonneg (eigenvalue_nonneg_of_isPositive ρ.pos a))
  rw [← ρ.spectralTrace_op_eq_one]
  simpa [spectralTrace] using hsummable.hasSum

/-! ## Normalization of positive trace-class operators -/

namespace DensityOperator

/-- Normalize a nonzero positive trace-class operator to a density operator. -/
noncomputable def normalizePositive
    (T : H →L[ℂ] H) (hpos : T.IsPositive)
    (htrace : IsTraceClass T) (hne : T ≠ 0) : DensityOperator H := by
  let r : ℝ := (htrace.realTrace hpos.isSelfAdjoint)⁻¹
  have hZpos := htrace.realTrace_pos hpos hne
  exact {
    op := (r : ℂ) • T
    pos := hpos.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hZpos.le))
    isTraceClass := (traceClassSubmodule (H := H)).smul_mem (r : ℂ) htrace
    trace_eq_one := by
      change traceClassTrace ((r : ℂ) • (⟨T, htrace⟩ : traceClassSubmodule (H := H))) = 1
      rw [map_smul]
      change (r : ℂ) * htrace.trace = 1
      rw [← htrace.coe_realTrace hpos.isSelfAdjoint]
      dsimp [r]
      exact_mod_cast inv_mul_cancel₀ (ne_of_gt hZpos)
  }

@[simp]
theorem normalizePositive_op
    (T : H →L[ℂ] H) (hpos : T.IsPositive)
    (htrace : IsTraceClass T) (hne : T ≠ 0) :
    (normalizePositive T hpos htrace hne).op = (htrace.realTrace hpos.isSelfAdjoint)⁻¹ • T := by
  change (((htrace.realTrace hpos.isSelfAdjoint)⁻¹ : ℝ) : ℂ) • T =
    (htrace.realTrace hpos.isSelfAdjoint)⁻¹ • T
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end DensityOperator

end QuantumTheory
