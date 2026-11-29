module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

public section

set_option linter.style.header false

/-!
# Adjoint conjugation of bounded operators

Conjugation `T ↦ U T U†`, its differentiation and rank-one identities, and
eigenspace transport under a unitary conjugating operator.
-/

noncomputable section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

namespace ContinuousLinearMap

/-- Conjugation of a bounded operator by another bounded operator and its adjoint. -/
@[expose] noncomputable def adjointConjugate (U T : H →L[𝕜] H) : H →L[𝕜] H :=
  U * T * star U

/-- For a differentiable path of bounded operators `U`, the adjoint conjugate of a fixed `T` has
the stated derivative. No unitarity assumption on `U` is needed. -/
theorem hasDerivAt_adjointConjugate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →L[ℂ] H} {U' : H →L[ℂ] H} {x : ℝ}
    (hU : HasDerivAt U U' x) (T : H →L[ℂ] H) :
    HasDerivAt (fun s => adjointConjugate (U s) T)
      (U' * T * star (U x) + U x * T * star U') x := by
  have hfun :
      (fun s : ℝ => U s * T) * (fun s => star (U s)) =
        fun s => adjointConjugate (U s) T := by
    funext s
    simp only [Pi.mul_apply, adjointConjugate]
  rw [← hfun]
  exact (hU.mul_const T).mul hU.star

/-- Adjoint conjugation transports a rank-one operator by applying the conjugating operator to both
vectors. -/
theorem adjointConjugate_rankOne (U : H →L[𝕜] H) (x y : H) :
    adjointConjugate U (InnerProductSpace.rankOne 𝕜 x y) =
      InnerProductSpace.rankOne 𝕜 (U x) (U y) := by
  change (U.comp (InnerProductSpace.rankOne 𝕜 x y)).comp (star U) = _
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]


/-- Package the two-sided adjoint inverse laws as Mathlib's unitary subtype. -/
@[expose] def unitaryOfAdjointInverse (U : H →L[𝕜] H)
    (hleft : star U * U = 1) (hright : U * star U = 1) :
    unitary (H →L[𝕜] H) :=
  ⟨U, Unitary.mem_iff.mpr ⟨hleft, hright⟩⟩

/-- Unitary conjugation maps each eigenspace to the corresponding eigenspace with the same
eigenvalue. -/
theorem eigenspace_adjointConjugate (U T : H →L[𝕜] H)
    (hleft : star U * U = 1) (hright : U * star U = 1) (μ : 𝕜) :
    Module.End.eigenspace ((adjointConjugate U T : H →L[𝕜] H) : H →ₗ[𝕜] H) μ =
      Submodule.map
        (Unitary.linearIsometryEquiv (unitaryOfAdjointInverse U hleft hright)).toLinearEquiv.toLinearMap
        (Module.End.eigenspace (T : H →ₗ[𝕜] H) μ) := by
  let e : H ≃ₗ[𝕜] H :=
    (Unitary.linearIsometryEquiv (unitaryOfAdjointInverse U hleft hright)).toLinearEquiv
  change _ = Submodule.map e.toLinearMap _
  ext x
  rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change e (T (e.symm x)) = μ • x ↔ T (e.symm x) = μ • e.symm x
  calc
    e (T (e.symm x)) = μ • x ↔ e (T (e.symm x)) = e (μ • e.symm x) := by
      rw [map_smul, e.apply_symm_apply]
    _ ↔ T (e.symm x) = μ • e.symm x := e.injective.eq_iff

/-- Corresponding eigenspaces have the same finite dimension under unitary conjugation. -/
theorem finrank_eigenspace_adjointConjugate (U T : H →L[𝕜] H)
    (hleft : star U * U = 1) (hright : U * star U = 1) (μ : 𝕜) :
    Module.finrank 𝕜
        (Module.End.eigenspace ((adjointConjugate U T : H →L[𝕜] H) : H →ₗ[𝕜] H) μ) =
      Module.finrank 𝕜 (Module.End.eigenspace (T : H →ₗ[𝕜] H) μ) := by
  rw [eigenspace_adjointConjugate U T hleft hright μ]
  exact (Unitary.linearIsometryEquiv
    (unitaryOfAdjointInverse U hleft hright)).toLinearEquiv.finrank_map_eq _

end ContinuousLinearMap
