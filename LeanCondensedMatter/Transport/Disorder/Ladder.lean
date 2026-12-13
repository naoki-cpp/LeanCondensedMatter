import LeanCondensedMatter.Transport.Disorder.Moments
import Mathlib.Logic.Function.Iterate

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

The public algebra is intentionally small: the RA kernel, finite fixed-point iterates, and
conditional resummation on any normed complex coefficient space when `I - L` is a unit. The
fixed-point/resummation algebra is stated for an arbitrary complex normed space so invariant model
subspaces can use the same theorems directly. No convergence, geometric-series expansion, Ward
identity, SCBA closure, crossed diagram, or thermodynamic limit is asserted here.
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

end FiniteDisorderEnsemble

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Finite fixed-point ladder iterate. `n = 0` is the bare vertex and each successor performs the
exact algebraic update `Γ ↦ J + L(Γ)`. -/
noncomputable def finiteLadderVertex
    (ladder : V →L[ℂ] V)
    (bareVertex : V) (n : ℕ) : V :=
  (fun v : V => bareVertex + ladder v)^[n + 1] 0

/-- Resummed ladder vertex when the shifted ladder endomorphism `I - L` is a unit. -/
noncomputable def resummedLadderVertex
    (ladder : V →L[ℂ] V)
    (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) : V :=
  (↑(hinvertible.unit⁻¹) : V →L[ℂ] V) bareVertex

/-- Resummed ladder vertices depend complex-linearly on the supplied bare vertex. -/
@[simp]
theorem resummedLadderVertex_smul
    (ladder : V →L[ℂ] V)
    (hinvertible : IsUnit (1 - ladder))
    (scalar : ℂ)
    (bareVertex : V) :
    resummedLadderVertex ladder hinvertible (scalar • bareVertex) =
      scalar • resummedLadderVertex ladder hinvertible bareVertex := by
  simp [resummedLadderVertex]

/-- The conditional resummation satisfies the exact ladder fixed-point equation. -/
theorem resummedLadderVertex_fixedPoint
    (ladder : V →L[ℂ] V)
    (hinvertible : IsUnit (1 - ladder))
    (bareVertex : V) :
    resummedLadderVertex ladder hinvertible bareVertex =
      bareVertex + ladder (resummedLadderVertex ladder hinvertible bareVertex) := by
  apply (sub_eq_iff_eq_add).mp
  change ((1 - ladder) * (↑(hinvertible.unit⁻¹) : V →L[ℂ] V)) bareVertex = bareVertex
  simpa using
    congrArg (fun T : V →L[ℂ] V => T bareVertex) hinvertible.mul_val_inv

/-- When `I - L` is a unit, the ladder fixed point is unique. -/
theorem eq_resummedLadderVertex_of_fixedPoint
    (ladder : V →L[ℂ] V)
    (hinvertible : IsUnit (1 - ladder))
    (bareVertex dressedVertex : V)
    (hfixed : dressedVertex = bareVertex + ladder dressedVertex) :
    dressedVertex = resummedLadderVertex ladder hinvertible bareVertex := by
  have hshifted : (1 - ladder) dressedVertex = bareVertex :=
    (sub_eq_iff_eq_add).2 hfixed
  unfold resummedLadderVertex
  rw [← hshifted, ← mul_apply_eq_comp, hinvertible.val_inv_mul, one_apply_eq_self]

end
end Transport
end QuantumTheory
