import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import LeanCondensedMatter.Analysis.Operator.POVM.Basic
import LeanCondensedMatter.Analysis.Operator.Spectral.EigenvectorFamily
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.InnerProductSpace.Positive

set_option linter.style.header false

/-!
# Quantum theory postulates

States, bounded observables, Born probabilities for POVMs, and closed-system unitary evolution
on a complex Hilbert space. Measurement-induced state updates and composite systems are outside
the scope of this file.
-/

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace QuantumTheory

/-- A density operator is a positive trace-class operator with trace one. -/
structure DensityOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The operator representing the quantum state. -/
  op : H →L[ℂ] H
  pos : op.IsPositive
  isTraceClass : IsTraceClass op
  trace_eq_one : isTraceClass.trace = 1

/-- A bounded observable is a self-adjoint bounded operator on the system Hilbert space. -/
def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { A : H →L[ℂ] H // IsSelfAdjoint A }

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed-system state evolution is `ρ ↦ U ρ U†` for a unitary operator `U`. -/
def DensityOperator.unitaryConjugate (ρ : DensityOperator H)
    (U : unitary (H →L[ℂ] H)) : DensityOperator H where
  op := adjointConjugate (U : H →L[ℂ] H) ρ.op
  pos := ρ.pos.conj_adjoint (U : H →L[ℂ] H)
  isTraceClass := ρ.isTraceClass.adjointConjugate (U : H →L[ℂ] H)
  trace_eq_one :=
    (ρ.isTraceClass.trace_adjointConjugate (U : H →L[ℂ] H)
      (Unitary.mem_iff.mp U.property).1).trans ρ.trace_eq_one

end QuantumTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Born distribution of a POVM `P` in state `ρ`. For a measurable event `B`, its mass is
`Tr(ρ P(B))`, represented here by the spectral mixture of vector measures. -/
def POVM.bornMeasure (P : POVM H Ω) (ρ : QuantumTheory.DensityOperator H) : Measure Ω :=
  Measure.sum fun a : EigenvectorIndex ρ.op =>
    ENNReal.ofReal a.1.1 • P.vectorMeasure (eigenvectorFamily ρ.isTraceClass.isCompact a)
