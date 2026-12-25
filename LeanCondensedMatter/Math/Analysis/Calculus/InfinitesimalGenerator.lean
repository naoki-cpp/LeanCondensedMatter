import Mathlib.Algebra.Group.Action.End
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Infinitesimal generators along one-parameter actions

For a representation ρ and a one-parameter subgroup γ, use `ρ.comp γ`.
The target monoid acts on the orbit space, which need not be linear.
Only the observed orbit must be differentiable at zero.
-/

/-- Pointwise infinitesimal action on an observation `f`. Taking `f = id`
gives the vector derivative when the orbit space is itself normed. -/
noncomputable def MonoidHom.infinitesimalGenerator {M X W : Type*}
    [Monoid M] [MulAction M X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (γ : Multiplicative ℝ →* M) (f : X → W) (x : X)
    (_hd : DifferentiableAt ℝ (fun t : ℝ => f (γ (Multiplicative.ofAdd t) • x)) 0) : W :=
  deriv (fun t : ℝ => f (γ (Multiplicative.ofAdd t) • x)) 0

/-- Translations along a fixed vector, acting on points of an affine chart. -/
noncomputable def translationAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : Multiplicative ℝ →* Function.End E where
  toFun t x := x + t.toAdd • v
  map_one' := by
    funext x
    change x + (0 : ℝ) • v = x
    simp
  map_mul' s t := by
    funext x
    change x + (s.toAdd + t.toAdd) • v = x + t.toAdd • v + s.toAdd • v
    rw [add_smul, add_comm (s.toAdd • v), add_assoc]
