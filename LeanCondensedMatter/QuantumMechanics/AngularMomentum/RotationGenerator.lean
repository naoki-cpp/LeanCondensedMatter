import Mathlib.Algebra.Group.Action.Defs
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
noncomputable def orbitalAngularMomentum {X W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (rotation : AddAction ℝ X) (f : X → W) (x : X)
    (_hd : DifferentiableAt ℝ (fun t : ℝ => f (rotation.toVAdd.vadd t x)) 0) : W :=
  (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => f (rotation.toVAdd.vadd t x)) 0

end QuantumTheory
