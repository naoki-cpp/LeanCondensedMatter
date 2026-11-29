import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation

set_option linter.style.header false

/-!
# Axiomatic quantum theory: minimal postulates

Minimal formalization of the standard (Dirac–von Neumann) axiomatic quantum theory:
the state-vector representation postulate, the definition of an observable, and the expectation
value they jointly define.

See `docs/model-and-assumptions.md` for the physics-to-Lean correspondence and
scope notes.
-/

namespace QuantumTheory

/-- **State space postulate.** A pure state of a quantum system has a unit-vector representative in
a complex Hilbert space `H`. `StateVector H` stores the representative rather than identifying
vectors that differ by global phase. -/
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
noncomputable def Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  selfAdjoint (H →L[ℂ] H)

variable [CompleteSpace H]
variable (A : Observable H) (ψ : StateVector H)

/-- The real observable expectation of a normalized vector representative is the general
lossless diagonal matrix element. -/
noncomputable def observableExpValue : ℝ :=
  ContinuousLinearMap.diagonalExpectationValue A.1 A.2 ψ.1

/-- Embedding the real expectation into `ℂ` recovers the vector matrix element exactly. -/
@[simp]
theorem coe_observableExpValue :
    (observableExpValue A ψ : ℂ) = inner ℂ ψ.1 (A.1 ψ.1) :=
  ContinuousLinearMap.coe_diagonalExpectationValue_right A.1 A.2 ψ.1

/-- **Phase indeterminacy.** Multiplying a representative by a unit-modulus complex number (a global
phase) does not change the expectation value of any observable. -/
theorem expValue_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    inner ℂ (phaseState c hc ψ).1 (A.1 (phaseState c hc ψ).1) =
      inner ℂ ψ.1 (A.1 ψ.1) := by
  change inner ℂ (c • ψ.1) (A.1 (c • ψ.1)) = inner ℂ ψ.1 (A.1 ψ.1)
  have h1 : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  simp only [map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, h1, one_mul]

/-- The lossless real vector-state observable expectation is also invariant under global phase. -/
theorem observableExpValue_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    observableExpValue A (phaseState c hc ψ) = observableExpValue A ψ := by
  apply Complex.ofReal_injective
  simp only [coe_observableExpValue]
  exact expValue_smul_of_norm_eq_one A ψ hc

end QuantumTheory
