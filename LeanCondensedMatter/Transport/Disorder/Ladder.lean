import LeanCondensedMatter.Transport.Disorder.Finite
import Mathlib.Analysis.Normed.Operator.Mul

set_option linter.style.header false

/-!
# Retarded-advanced ladder algebra

This module owns the bounded algebra shared by non-crossing vertex corrections. For a finite
disorder ensemble and supplied retarded/advanced Green operators, the ladder action is

```text
L_RA(Γ) = C₂(Gᴿ Γ Gᴬ),
```

where `C₂ = E[V (·) V]` is the same canonical exact second-moment action used by the Born
self-energy. The ladder itself is represented as a bounded complex-linear map, so downstream clean,
SCBA, and other consumers can supply whichever Green operators their approximation requires.

Using the same second-moment kernel in the self-energy and vertex channels is motivated by the
conserving-approximation framework of Baym and Kadanoff, *Phys. Rev.* **124**, 287–299 (1961),
[doi:10.1103/PhysRev.124.287](https://doi.org/10.1103/PhysRev.124.287). No Φ-derivability or Ward
identity is asserted here.

The module owns the disorder-specific RA action and its norm estimate. Inversion and
affine iteration are general bounded-linear-map operations, not disorder constructions.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

namespace FiniteDisorderEnsemble

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Finite second-moment ladder map `Γ ↦ C₂(Gᴿ Γ Gᴬ)` for supplied left/right Green operators.
The same exact second moment owns both this map and the finite Born self-energy. -/
noncomputable def retardedAdvancedLadderCLM
    (retardedGreen advancedGreen : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ensemble.secondMoment.comp
    ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) retardedGreen advancedGreen)

/-- Evaluation of the finite second-moment ladder is the expected operator insertion
`C₂(Gᴿ Γ Gᴬ)`. -/
@[simp]
theorem retardedAdvancedLadderCLM_apply
    (retardedGreen advancedGreen vertex : H →L[ℂ] H) :
    ensemble.retardedAdvancedLadderCLM retardedGreen advancedGreen vertex =
      ensemble.secondMoment (retardedGreen * vertex * advancedGreen) :=
  rfl

/-- Retain the actual second-moment norm for the supplied-Green ladder.
The RA order is that of Sinitsyn et al., arXiv:cond-mat/0602598, Eq. (11);
the bound concerns the finite operator map, not their momentum integral. -/
theorem norm_retardedAdvancedLadderCLM_le (leftGreen rightGreen : H →L[ℂ] H) :
    ‖ensemble.retardedAdvancedLadderCLM leftGreen rightGreen‖ ≤
      ‖ensemble.secondMoment‖ * ‖leftGreen‖ * ‖rightGreen‖ := by
  rw [retardedAdvancedLadderCLM, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _) (norm_nonneg _))

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
