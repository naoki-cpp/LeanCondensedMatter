import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.SpinHalf
import Mathlib.Order.Prod.Lex.Basic

set_option linter.style.header false

/-!
# Two-component discrete-mode one-particle operators

The two-component mode type pairs an arbitrary index (position, momentum, or another
basis label) with the spin index. Lexicographic order supports downstream finite Fock
coordinates; the algebraic internal action needs neither spatial geometry nor finitely
many blocks and does not depend on particle statistics.

The internal two-level matrix representation is distinguished from its physical
spin-space interpretation: the former uses `InternalSpace.PauliMatrix`, while the latter
is selected by `QuantumTheory.SpinHalf.spinMatrix`.
-/

namespace QuantumTheory
namespace SpinfulModes

open scoped BigOperators

noncomputable section

/-- Lexicographic product of an arbitrary block label and a two-component spin index. -/
abbrev SpinfulMode (Site : Type*) := Site ×ₗ Fin 2

/-- Canonical paired mode with block label `x` and spin label `s`. -/
def spinfulMode {Site : Type*} (x : Site) (s : Fin 2) : SpinfulMode Site :=
  toLex (x, s)

/-- Lift spatial geometry to the spinful lattice: the two spin modes at a
spatial site have identical coordinates. -/
def spinfulGeometry {Site E : Type*} (geometry : Site → E) :
    SpinfulMode Site → E := fun x => geometry (ofLex x).1

/-- Applying an internal matrix identically in every block is complex-linear in that matrix. -/
noncomputable def internalOneBodyLinear
    {Site : Type*} :
    InternalSpace.PauliMatrix →ₗ[ℂ]
      ((SpinfulMode Site →₀ ℂ) →ₗ[ℂ] (SpinfulMode Site →₀ ℂ)) :=
  (Finsupp.blockDiagonalLinear (toLex : Site × Fin 2 ≃ SpinfulMode Site)).comp (LinearMap.pi fun _ : Site => LinearMap.id)

variable {Site : Type*}

/-- One-particle spin-1/2 observable as a real-linear function of spin space. -/
noncomputable def spinOneBodyLinear
    (spinScale : ℝ) :
    QuantumTheory.SpinHalf.SpinSpace →ₗ[ℝ]
      ((SpinfulMode Site →₀ ℂ) →ₗ[ℂ] (SpinfulMode Site →₀ ℂ)) :=
  ((internalOneBodyLinear (Site := Site)).restrictScalars ℝ).comp
    (QuantumTheory.SpinHalf.spinMatrix spinScale)


end
end SpinfulModes
end QuantumTheory
