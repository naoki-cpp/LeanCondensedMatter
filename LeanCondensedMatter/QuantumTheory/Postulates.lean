import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import LeanCondensedMatter.Analysis.Operator.POVM.Basic
import LeanCondensedMatter.Analysis.Operator.Spectral.EigenvectorFamily
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.InnerProductSpace.Positive

set_option linter.style.header false

/-!
# Quantum theory postulates

The implemented physical postulates of the density-operator formulation:

* A system is described on a complex Hilbert space; states are positive trace-class operators
  of trace one.
* Bounded observables are self-adjoint operators.
* The probability distribution of a measurement is the Born measure of its POVM.
* Closed-system state evolution is conjugation by a unitary propagator.

Only the defining physical laws and their well-definedness proofs are here. Normalization of
the Born distribution, its trace formula, purity, Hamiltonian-generated dynamics, equations
of motion and picture equivalence are consequences developed downstream.
Measurement instruments, conditional state updates and general system composition are not
yet included. The observable postulate is restricted here to bounded operators.

No extra Lean axioms are assumed.
-/

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace QuantumTheory

/-- A density operator is a positive trace-class operator with trace one. -/
structure DensityOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The bounded operator representing the mixed state. -/
  op : H →L[ℂ] H
  pos : op.IsPositive
  isTraceClass : IsTraceClass op
  trace_eq_one : isTraceClass.trace = 1

/-- A bounded observable is a self-adjoint bounded operator on the system Hilbert space. -/
def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { A : H →L[ℂ] H // IsSelfAdjoint A }

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Closed-system dynamics acts on a density state by unitary conjugation. -/
def DensityOperator.unitaryConjugate (ρ : DensityOperator H)
    (U : unitary (H →L[ℂ] H)) : DensityOperator H where
  op := adjointConjugate (U : H →L[ℂ] H) ρ.op
  pos := ρ.pos.conj_adjoint (U : H →L[ℂ] H)
  isTraceClass := ρ.isTraceClass.adjointConjugate (U : H →L[ℂ] H)
  trace_eq_one :=
    (ρ.isTraceClass.trace_adjointConjugate (U : H →L[ℂ] H)
      (Unitary.mem_iff.mp U.property).1).trans ρ.trace_eq_one

end QuantumTheory

open QuantumTheory

namespace POVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A density state's Born measure is the positive mixture of its vector measures. -/
def bornMeasure (P : POVM H Ω) (ρ : DensityOperator H) : Measure Ω :=
  Measure.sum fun a : EigenvectorIndex ρ.op =>
    ENNReal.ofReal a.1.1 • P.vectorMeasure (eigenvectorFamily ρ.isTraceClass.isCompact a)

end POVM
