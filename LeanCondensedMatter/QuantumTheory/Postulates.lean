import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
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

/-- The canonical quantum density state is Physlib's positive trace-class operator of trace one. -/
abbrev DensityOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := QuantumMechanics.DensityOperator H

namespace DensityOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The underlying bounded operator. -/
abbrev op (ρ : DensityOperator H) : H →L[ℂ] H := ρ.val.toOperator

/-- The underlying operator is positive. -/
theorem pos (ρ : DensityOperator H) : ρ.op.IsPositive :=
  nonneg_iff_isPositive.mp ρ.property.1

/-- The underlying operator is trace class. -/
theorem isTraceClass (ρ : DensityOperator H) : IsTraceClass ρ.op :=
  ρ.val.isTraceClass

/-- The trace of a density state is one. -/
theorem trace_eq_one (ρ : DensityOperator H) : ρ.isTraceClass.trace = 1 := by
  change TraceClass.trace (TraceClass.ofOperator ρ.op ρ.isTraceClass) = 1
  have h : TraceClass.ofOperator ρ.op ρ.isTraceClass = ρ.val :=
    TraceClass.toOperator_injective rfl
  rw [h]
  exact ρ.property.2

/-- Construct a density state from a positive trace-class operator with trace one. -/
def ofTraceClass (T : H →L[ℂ] H) (hpos : T.IsPositive) (hT : IsTraceClass T)
    (hnorm : hT.trace = 1) : DensityOperator H :=
  ⟨TraceClass.ofOperator T hT, nonneg_iff_isPositive.mpr hpos, hnorm⟩

end DensityOperator

/-- A bounded observable is a self-adjoint bounded operator on the system Hilbert space. -/
def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { A : H →L[ℂ] H // IsSelfAdjoint A }

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed-system state evolution is `ρ ↦ U ρ U†` for a unitary operator `U`. -/
def DensityOperator.unitaryConjugate (ρ : DensityOperator H)
    (U : unitary (H →L[ℂ] H)) : DensityOperator H :=
  DensityOperator.ofTraceClass
    (adjointConjugate (U : H →L[ℂ] H) ρ.op)
    (ρ.pos.conj_adjoint (U : H →L[ℂ] H))
    (ρ.isTraceClass.adjointConjugate (U : H →L[ℂ] H))
    ((ρ.isTraceClass.trace_adjointConjugate (U : H →L[ℂ] H)
      (Unitary.mem_iff.mp U.property).1).trans ρ.trace_eq_one)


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
