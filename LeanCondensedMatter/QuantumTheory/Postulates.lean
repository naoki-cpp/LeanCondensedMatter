import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation

set_option linter.style.header false

/-!
# Axiomatic quantum theory: minimal postulates

Minimal formalization of the standard (Dirac–von Neumann) axiomatic quantum theory:
normalized vector representatives for pure density operators and the definition of a bounded
observable. Physical states and expectations are owned by the density-operator layer.

See `docs/model-and-assumptions.md` for the physics-to-Lean correspondence and
scope notes.
-/

namespace QuantumTheory

/-- A normalized vector representative used to construct rank-one density operators.
`StateVector H` is a computational representative, not the physical state type. -/
def StateVector (H : Type*) [NormedAddCommGroup H] :=
  { ψ : H // ‖ψ‖ = 1 }

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multiplication of a normalized state representative by a unit complex phase. -/
def phaseState (c : ℂ) (hc : ‖c‖ = 1) (ψ : StateVector H) : StateVector H :=
  ⟨c • ψ.1, by rw [norm_smul, hc, ψ.2, one_mul]⟩

@[simp]
theorem phaseState_val (c : ℂ) (hc : ‖c‖ = 1) (ψ : StateVector H) :
    (phaseState c hc ψ).1 = c • ψ.1 :=
  rfl

/-- **Observable (definition).** An observable is a self-adjoint bounded linear operator
on the state space. Self-adjointness guarantees real diagonal matrix elements; it is
not an independent postulate but the defining property that makes an operator eligible to
represent a measurable physical quantity. -/
def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { A : H →L[ℂ] H // IsSelfAdjoint A }

end QuantumTheory
