import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option linter.style.header false

/-!
# Normalized continuous linear functionals

This module owns the minimal normalized continuous linear-functional interface used by bounded
linear response. It is independent of free dynamics, propagators, ensembles, and Dyson-series infrastructure.

Positivity is intentionally not part of this interface: the algebraic linear-response arguments
only require a continuous linear functional normalized on the identity. Physical state and density
operator constructions may provide stronger properties in downstream modules.
A state on a unital C*-algebra requires positivity as well as normalization at the identity;
see Bratteli and Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, §2.3.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A normalized continuous linear functional on bounded operators.

Positivity is intentionally not part of this minimal interface: it is unnecessary for the
algebraic first derivative underlying the Kubo formula. -/
structure NormalizedFunctional (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The underlying continuous linear functional on bounded operators. -/
  toContinuousLinearMap : (H →L[ℂ] H) →L[ℂ] ℂ
  map_one : toContinuousLinearMap 1 = 1

instance : CoeFun (NormalizedFunctional H) fun _ => (H →L[ℂ] H) → ℂ :=
  ⟨fun expectation => expectation.toContinuousLinearMap⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Pull a normalized functional back along a continuous linear operator map that preserves the
identity. No positivity or multiplicativity assumption is needed for this minimal linear-response
interface. -/
noncomputable def NormalizedFunctional.pullback
    (expectation : NormalizedFunctional K)
    (Φ : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) : NormalizedFunctional H where
  toContinuousLinearMap := expectation.toContinuousLinearMap.comp Φ
  map_one := by
    simpa [hΦ] using expectation.map_one

@[simp]
theorem NormalizedFunctional.pullback_apply
    (expectation : NormalizedFunctional K)
    (Φ : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K))
    (hΦ : Φ 1 = 1) (A : H →L[ℂ] H) :
    expectation.pullback Φ hΦ A = expectation (Φ A) :=
  rfl

/-- The connected correlation with the identity in the first slot vanishes for a normalized
functional. -/
@[simp]
theorem NormalizedFunctional.connectedCorrelation_one_left
    (expectation : NormalizedFunctional H) (A : H →L[ℂ] H) :
    connectedCorrelation expectation 1 A = 0 := by
  change expectation (1 * A) -
    expectation.toContinuousLinearMap 1 * expectation A = 0
  simp only [one_mul, expectation.map_one, one_mul, sub_self]

/-- The connected correlation with the identity in the second slot vanishes for a normalized
functional. -/
@[simp]
theorem NormalizedFunctional.connectedCorrelation_one_right
    (expectation : NormalizedFunctional H) (A : H →L[ℂ] H) :
    connectedCorrelation expectation A 1 = 0 := by
  change expectation (A * 1) -
    expectation A * expectation.toContinuousLinearMap 1 = 0
  simp only [mul_one, expectation.map_one, sub_self]

end
end LinearResponse
end QuantumTheory
