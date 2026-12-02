import Mathlib.Analysis.InnerProductSpace.Adjoint
import LeanCondensedMatter.Algebra.Star.UnitaryEvolution
import LeanCondensedMatter.Analysis.Operator.UnitaryEvolution

/-!
# Hilbert-space Heisenberg evolution

The algebraic and norm laws belong to `Analysis.Algebra.UnitaryEvolution`.
This reducible specialization fixes the real time parameter and bounded-operator algebra
before elaborating the general conjugation, avoiding repeated instance inference in response proofs.
-/

namespace QuantumTheory.LinearResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The general unitary-group conjugation specialized to bounded quantum dynamics. -/
noncomputable abbrev heisenbergEvolution
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (t : ℝ) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  UnitaryEvolution.conjugation (G := ℝ) (R := H →L[ℂ] H) U t

end QuantumTheory.LinearResponse
