module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

public section

set_option linter.style.header false

/-!
# Continuous commutators and adjoint conjugation

The continuous commutator and adjoint conjugation `T ↦ U T U†` with its calculus.
-/

/-- The commutator `a * b - b * a` as a continuous bilinear map. The normed
algebra need not have a unit, an adjoint, or be complete. -/
@[expose] noncomputable def ContinuousLinearMap.commutator (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    A →L[𝕜] A →L[𝕜] A :=
  ContinuousLinearMap.mul 𝕜 A - (ContinuousLinearMap.mul 𝕜 A).flip

noncomputable section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

namespace ContinuousLinearMap

/-- Conjugation of a bounded operator by another bounded operator and its adjoint. -/
@[expose] noncomputable def adjointConjugate (U T : H →L[𝕜] H) : H →L[𝕜] H :=
  U * T * star U

/-- Differentiate the adjoint conjugation of a varying operator. The fixed-operator case
is obtained by taking a constant path; no unitarity assumption is needed. -/
theorem hasDerivAt_adjointConjugate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U T : ℝ → H →L[ℂ] H} {U' T' : H →L[ℂ] H} {x : ℝ}
    (hU : HasDerivAt U U' x) (hT : HasDerivAt T T' x) :
    HasDerivAt (fun s => adjointConjugate (U s) (T s))
      ((U' * T x + U x * T') * star (U x) + U x * T x * star U') x := by
  exact (hU.mul hT).mul hU.star

/-- Adjoint conjugation transports a rank-one operator by applying the conjugating operator to both
vectors. -/
theorem adjointConjugate_rankOne (U : H →L[𝕜] H) (x y : H) :
    adjointConjugate U (InnerProductSpace.rankOne 𝕜 x y) =
      InnerProductSpace.rankOne 𝕜 (U x) (U y) := by
  change (U.comp (InnerProductSpace.rankOne 𝕜 x y)).comp (star U) = _
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

end ContinuousLinearMap
