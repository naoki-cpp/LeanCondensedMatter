import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Angular momentum along a spatial rotation subgroup

The action parameter is the signed angle about a fixed axis. On coefficients
use the forward action, and on wavefunction arguments use the inverse action.
The group laws alone do not specify a spatial interpretation. The concrete
realizations supply it. Differentiability is required only on the observed orbit.
-/

namespace QuantumTheory

/-- The generator iℏ d/dt at zero of a one-parameter rotation, evaluated through
`f`. This pointwise definition makes no boundedness assumption on the generator. -/
noncomputable def orbitalAngularMomentum {M X W : Type*} [Monoid M] [MulAction M X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (rotation : Multiplicative ℝ →* M) (f : X → W) (x : X)
    (hd : DifferentiableAt ℝ (fun t : ℝ => f (rotation (Multiplicative.ofAdd t) • x)) 0) : W :=
  (Complex.I * (ℏ : ℂ)) • rotation.infinitesimalGenerator f x hd

end QuantumTheory
