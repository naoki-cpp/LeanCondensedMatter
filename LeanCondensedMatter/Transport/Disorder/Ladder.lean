import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul

set_option linter.style.header false

/-!
# Retarded-advanced ladder algebra

For a bounded complex-linear map on a normed algebra the ladder acts by
`L_RA(Γ) = C₂(Gᴿ Γ Gᴬ)`. Finite disorder supplies `C₂(X) = E[V X V]`.
The Green operators can be clean or self-consistently dressed.

Using the same second-moment kernel in the self-energy and vertex channels is motivated by the
conserving-approximation framework of Baym and Kadanoff, *Phys. Rev.* **124**, 287–299 (1961),
[doi:10.1103/PhysRev.124.287](https://doi.org/10.1103/PhysRev.124.287). No Φ-derivability or Ward
identity is asserted here.

The module owns the disorder-specific RA action and its norm estimate. Inversion and
affine iteration are general bounded-linear-map operations, not disorder constructions.
-/

namespace QuantumTheory.Transport

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (C₂ : A →L[ℂ] A)

/-- Retarded–advanced ladder for a supplied bounded kernel on a normed algebra. -/
noncomputable def retardedAdvancedLadderCLM
    (retardedGreen advancedGreen : A) : A →L[ℂ] A :=
  C₂.comp (ContinuousLinearMap.mulLeftRight ℂ A retardedGreen advancedGreen)

/-- Evaluation of the ladder is the expected operator insertion
`C₂(Gᴿ Γ Gᴬ)`. -/
@[simp]
theorem retardedAdvancedLadderCLM_apply
    (retardedGreen advancedGreen vertex : A) :
    retardedAdvancedLadderCLM C₂ retardedGreen advancedGreen vertex =
      C₂ (retardedGreen * vertex * advancedGreen) :=
  rfl

/-- Retain the actual second-moment norm for the supplied-Green ladder.
The RA order is that of Sinitsyn et al., arXiv:cond-mat/0602598, Eq. (11);
the bound concerns the supplied operator map, not their momentum integral. -/
theorem norm_retardedAdvancedLadderCLM_le (leftGreen rightGreen : A) :
    ‖retardedAdvancedLadderCLM C₂ leftGreen rightGreen‖ ≤
      ‖C₂‖ * ‖leftGreen‖ * ‖rightGreen‖ := by
  rw [retardedAdvancedLadderCLM, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _) (norm_nonneg _))

end QuantumTheory.Transport
