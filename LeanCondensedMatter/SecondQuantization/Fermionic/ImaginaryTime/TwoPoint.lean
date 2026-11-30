import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.TimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution

set_option linter.style.header false

/-!
# Canonical fermionic two-point operator in imaginary time

This module owns the diagram-independent operator

`Tτ cᵢ(τ) cⱼ†(τ')`.

It combines free imaginary-time evolution of the ladder operators with the common fermionic
`timeOrderedProduct`. Thermal modules apply state functionals to this operator, while diagrammatic
external-field modules relate it to their labelled representation.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-- The canonical fermionic two-point operator `Tτ cᵢ(τ) cⱼ†(τ')`. -/
noncomputable def twoPointTimeOrderedProduct (ε : Mode → ℝ)
    (i j : Mode) (τ τ' : ℝ) : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.timeOrderedProduct Common.Statistics.fermion
    (imaginaryTimeEvolve ε τ (annihilate i))
    (imaginaryTimeEvolve ε τ' (create j)) τ τ'

end Fermionic
end SecondQuantization
