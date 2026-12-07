import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization

set_option linter.style.header false

/-!
# Fermionic second-quantized discrete lattice currents

One-body lattice states, matrix units, hopping operators, and the local commutator identity are
defined upstream in `Geometry.Lattice.Discrete`. This module realizes those operators on the
fermionic Fock space using `dGamma` and proves the many-body continuity equation.
-/

open scoped BigOperators

namespace SecondQuantization
namespace Fermionic
namespace Lattice

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Site : Type*} [DecidableEq Site]

/-- The many-particle hopping Hamiltonian obtained by second-quantizing the one-particle hopping
operator. -/
noncomputable def hoppingHamiltonian (K : LocallyFiniteOperator ℂ Site) :
    AlgebraicFock ((Site →₀ ℂ)) →ₗ[ℂ]
      AlgebraicFock ((Site →₀ ℂ)) :=
  AlgebraicFock.dGamma ((Site →₀ ℂ)) K.operator

/-- Many-particle charge localized at one lattice site. -/
noncomputable def siteChargeDensity (q : ℂ) (x : Site) :
    AlgebraicFock ((Site →₀ ℂ)) →ₗ[ℂ]
      AlgebraicFock ((Site →₀ ℂ)) :=
  q • AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit (R := ℂ) x x)

/-- The oriented many-particle bond current. The convention is

`J_(x→y) = (i q / ℏ) dΓ(h_xy |x⟩⟨y| - h_yx |y⟩⟨x|)`.
-/
noncomputable def bondCurrent (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (x y : Site) :
    AlgebraicFock ((Site →₀ ℂ)) →ₗ[ℂ]
      AlgebraicFock ((Site →₀ ℂ)) :=
  ((Complex.I * q) / ℏ) • AlgebraicFock.dGamma ((Site →₀ ℂ)) (K.bondOperator x y)

/-- Bond current is antisymmetric under orientation reversal. -/
theorem bondCurrent_swap (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (x y : Site) :
    bondCurrent ℏ q K y x = -bondCurrent ℏ q K x y := by
  let D := AlgebraicFock.dGammaLieHom (Site →₀ ℂ)
  change ((Complex.I * q) / ℏ) • D (K.bondOperator y x) =
    -(((Complex.I * q) / ℏ) • D (K.bondOperator x y))
  rw [K.bondOperator_swap, map_neg, smul_neg]

/-- The algebraic discrete continuity equation on an arbitrary locally finite lattice. -/
theorem discrete_continuity (ℏ q : ℂ)
    (K : LocallyFiniteOperator ℂ Site) (x : Site) :
    (Complex.I / ℏ) •
          ⁅hoppingHamiltonian K, siteChargeDensity q x⁆ +
        ∑ y ∈ K.incident x, bondCurrent ℏ q K x y = 0 := by
  let D := AlgebraicFock.dGammaLieHom (Site →₀ ℂ)
  change (Complex.I / ℏ) • ⁅D K.operator, q • D (Finsupp.matrixUnit x x)⁆ +
    ∑ y ∈ K.incident x, ((Complex.I * q) / ℏ) • D (K.bondOperator x y) = 0
  rw [lie_smul, ← LieHom.map_lie D, K.lie_matrixUnit_self, map_neg, map_sum]
  simp only [smul_neg, smul_smul, Finset.smul_sum]
  rw [show (Complex.I / ℏ) * q = (Complex.I * q) / ℏ by ring, neg_add_cancel]

end Lattice
end Fermionic
end SecondQuantization
