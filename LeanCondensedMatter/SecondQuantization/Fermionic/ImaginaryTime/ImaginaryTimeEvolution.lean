import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Imaginary-time evolution under the free Hamiltonian

On `OccupationFock Mode`, the diagonal free Hamiltonian gives each basis vector
the factor `exp(τ E(n))`, with `E(n) = fermionEnergy ε n`. Creation and annihilation
carry shifts `+εᵢ` and `-εᵢ` respectively. This construction is algebraic; it does
not assert a bounded operator exponential on completed Fock space.

The algebraic evolution and energy-shift laws are defined in
`SecondQuantization.Common.ImaginaryTime.DiagonalEvolution`.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*}

/-- **The algebraic imaginary-time conjugation of an operator `A` under the free diagonal
evolution**: notation `A(τ) := e^{τH₀} A e^{-τH₀}` for the common basis-diagonal evolution at times `τ` and `-τ`.
It is well-defined for *any* algebraic linear map `A`, but this file does not construct analytic
operators or a completed Hilbert-space conjugation. -/
noncomputable def imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ε)) τ A

@[simp]
theorem imaginaryTimeEvolve_zero (ε : Mode → ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    imaginaryTimeEvolve ε 0 A = A :=
  Common.heisenbergEvolve_zero _ _

end Fermionic
end SecondQuantization
