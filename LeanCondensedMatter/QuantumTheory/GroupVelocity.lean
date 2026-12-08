import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# Group velocity from a dispersion

For a band energy written in physical momentum coordinates, the group velocity
in a unit direction is the directional derivative of the energy. A wave-vector
dispersion instead carries the factor 1/ℏ. No dimension, Hamiltonian, or
band index is fixed here. The derivative is total in Lean; the physical
interpretation requires differentiability at the point.
-/

namespace QuantumTheory

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Directional group velocity for a physical-momentum dispersion.
For a unit direction this is the corresponding Cartesian velocity component. -/
def groupVelocityAlong (energy : P → ℝ) (p direction : P) : ℝ :=
  deriv (fun t : ℝ => energy (p + t • direction)) 0

/-- A derivative along a physical momentum line gives its group velocity. -/
theorem groupVelocityAlong_eq_of_hasDerivAt
    (energy : P → ℝ) (p direction : P) (velocity : ℝ)
    (h : HasDerivAt (fun t : ℝ => energy (p + t • direction)) velocity 0) :
    groupVelocityAlong energy p direction = velocity :=
  h.deriv

/-- At differentiable points all directional velocities are the evaluations
of the same Fréchet derivative (the gradient in Euclidean coordinates). -/
theorem groupVelocityAlong_eq_fderiv
    (energy : P → ℝ) (p direction : P)
    (h : DifferentiableAt ℝ energy p) :
    groupVelocityAlong energy p direction = fderiv ℝ energy p direction := by
  have hline : HasDerivAt (fun t : ℝ => p + t • direction) direction 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add p
  have he : HasFDerivAt energy (fderiv ℝ energy p) (p + (0 : ℝ) • direction) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  exact (he.comp_hasDerivAt 0 hline).deriv

/-- For energy expressed as a function of wave vector, the physical velocity
is the wave-vector directional derivative divided by ℏ. -/
def waveVectorGroupVelocityAlong
    (hbar : ℝ) (energy : P → ℝ) (k direction : P) : ℝ :=
  groupVelocityAlong energy k direction / hbar

end

end QuantumTheory
