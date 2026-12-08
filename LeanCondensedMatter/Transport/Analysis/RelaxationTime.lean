module

public import Mathlib.Basic.Real.Basic

public section

set_option linter.style.header false

/-!
# Transport relaxation-time input

This module owns the positive time-scale datum and the zero-temperature longitudinal
conductivity formula used by phenomenological relaxation-time approximations.  A `PositiveTransportLifetime` is a current-relaxation time supplied to a
transport formula; it is deliberately distinct from a single-particle lifetime extracted from a
self-energy.

No microscopic scattering model, Born approximation, vertex correction, or exact DC limit is
encoded here.  Downstream derivations may later prove that a disorder calculation produces this
transport lifetime.
-/

namespace QuantumTheory
namespace Transport

/-- Positive transport relaxation time `τ_tr`.  Unless a downstream theorem derives it from a
microscopic collision or vertex problem, this datum is an explicit phenomenological input. -/
structure PositiveTransportLifetime where
  /-- Transport relaxation time. -/
  lifetime : ℝ
  lifetime_pos : 0 < lifetime

/-- Zero-temperature relaxation-time longitudinal conductivity with supplied Fermi-level
density of states and mean square velocity, and a uniform transport lifetime.
This is the phenomenological RTA expression, not a microscopic DC-limit theorem. -/
@[expose] noncomputable def fermiSurfaceRelaxationTimeConductivity
    (charge densityOfStates meanSquareVelocity : ℝ)
    (transportLifetime : PositiveTransportLifetime) : ℝ :=
  charge ^ 2 * densityOfStates * meanSquareVelocity * transportLifetime.lifetime

/-- Positivity follows from positive Fermi-surface factors and nonzero charge. -/
theorem fermiSurfaceRelaxationTimeConductivity_pos
    (charge densityOfStates meanSquareVelocity : ℝ)
    (transportLifetime : PositiveTransportLifetime)
    (hcharge : charge ≠ 0) (hdensity : 0 < densityOfStates)
    (hvelocity : 0 < meanSquareVelocity) :
    0 < fermiSurfaceRelaxationTimeConductivity charge densityOfStates meanSquareVelocity
      transportLifetime :=
  mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hcharge) hdensity) hvelocity)
    transportLifetime.lifetime_pos

end Transport
end QuantumTheory
