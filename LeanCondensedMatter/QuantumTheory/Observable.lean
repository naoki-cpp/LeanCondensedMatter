import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation

/-!
# Bounded observables

Self-adjoint bounded operators are the observable type used by the bounded quantum theory.
-/

namespace QuantumTheory

/-- **Observable (definition).** An observable is a self-adjoint bounded linear operator
on the state space. Self-adjointness guarantees real diagonal matrix elements; it is
not an independent postulate but the defining property that makes an operator eligible to
represent a measurable physical quantity. -/
def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { A : H →L[ℂ] H // IsSelfAdjoint A }

end QuantumTheory
