import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.DotProduct

set_option linter.style.header false

/-!
# Physical finite-dimensional Fourier geometry

This module owns the finite-dimensional physical Fourier phase `exp(i p·r / ℏ)`. Vectors are indexed coordinate families `Fin n → ℝ`.
Model-specific dispersion formulas do not belong here. Polar or spherical coordinate charts,
angular harmonics, Jacobians, and continuum-measure normalizations remain downstream.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

/-- Physical finite-dimensional Fourier phase `exp(i p·r / ℏ)` in Cartesian coordinates. -/
def physicalMomentumFourierPhase {n : ℕ}
    (hbar : ℝ) (momentum position : Fin n → ℝ) : ℂ :=
  Complex.exp
    (Complex.I * ((((dotProduct momentum position) / hbar : ℝ) : ℂ)))

end

end Transport
end QuantumTheory
