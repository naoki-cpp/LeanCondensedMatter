import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Trace
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Ops
import LeanCondensedMatter.Math.OperatorTheory.POVM.Basic
import Mathlib.Analysis.InnerProductSpace.Positive

set_option linter.style.header false

/-!
# Quantum theory postulates

States, bounded observables, Born probabilities for POVMs, and closed-system unitary evolution
on a complex Hilbert space. Measurement-induced state updates and composite systems are outside
the scope of this file.
-/

noncomputable section

open ContinuousLinearMap
open scoped ComplexOrder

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


variable {Ω : Type*} [MeasurableSpace Ω]

/-- Born's rule: the probability of a measurable event `B` is `Tr(ρ P(B))`. -/
def bornProbability (P : POVM H Ω) (ρ : DensityOperator H)
    (B : Set Ω) (hB : MeasurableSet B) : NNReal :=
  ⟨Complex.selfAdjointEquiv
      ⟨(ρ.isTraceClass.comp_right (P.effect B)).trace,
        (Complex.im_eq_zero_iff_isSelfAdjoint _).mp
          (Complex.nonneg_iff.mp
            (ρ.isTraceClass.trace_comp_right_nonneg ρ.pos (P.pos B hB))).2.symm⟩,
    (Complex.nonneg_iff.mp
      (ρ.isTraceClass.trace_comp_right_nonneg ρ.pos (P.pos B hB))).1⟩

end QuantumTheory
