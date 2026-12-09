import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.LocallyFiniteOperator
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Algebraic lattice geometry

Site positions and real bond coordinates specialize locally finite free-module operators
to complex lattice wavefunctions. The geometric commutators are independent of particle
statistics.
-/

open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Site : Type*}

/-- The canonical one-particle ket localized at a lattice site. -/
noncomputable def latticeKet (x : Site) : (Site →₀ ℂ) :=
  Finsupp.single x 1

/-! ## Site geometry and bond coordinates -/

/-- Positions of lattice sites in a real vector space. -/
structure LatticeGeometry (Site E : Type*) where
  /-- Position of each site. -/
  position : Site → E

namespace LatticeGeometry

variable {Site E : Type*} [AddCommGroup E]

/-- Oriented displacement from `x` to `y`. -/
def bondDisplacement (geometry : LatticeGeometry Site E) (x y : Site) : E :=
  geometry.position y - geometry.position x

variable [Module ℝ E]

/-- Scalar bond coordinate measured by a real linear functional. -/
def bondCoordinate (geometry : LatticeGeometry Site E)
    (direction : E →ₗ[ℝ] ℝ) (x y : Site) : ℝ :=
  direction (geometry.bondDisplacement x y)

/-- The actual diagonal real-space position operator, linear over the real
measurement direction. No finiteness or particle statistics is required. -/
noncomputable def directionalPosition (geometry : LatticeGeometry Site E) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) where
  toFun d := Finsupp.diagonalOperator (fun x => (d (geometry.position x) : ℂ))
  map_add' d e := by
    change Finsupp.diagonalOperator (fun x => (((d + e) (geometry.position x) : ℝ) : ℂ)) =
      Finsupp.diagonalOperator (fun x => (d (geometry.position x) : ℂ)) +
        Finsupp.diagonalOperator (fun x => (e (geometry.position x) : ℂ))
    rw [← map_add]
    congr 1
    funext x
    exact Complex.ofReal_add _ _
  map_smul' r d := by
    change Finsupp.diagonalOperator (fun x => (((r • d) (geometry.position x) : ℝ) : ℂ)) =
      (r : ℂ) • Finsupp.diagonalOperator (fun x => (d (geometry.position x) : ℂ))
    rw [← map_smul]
    congr 1
    funext x
    exact Complex.ofReal_mul _ _

/-- A position commutator multiplies each matrix entry of any endomorphism by its
oriented bond coordinate. No locality, finite lattice, or particle statistics is needed. -/
theorem lie_directionalPosition_latticeKet
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (A : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (x y : Site) :
    ⁅A, geometry.directionalPosition direction⁆ (latticeKet y) x =
      (geometry.bondCoordinate direction x y : ℂ) * A (latticeKet y) x := by
  simpa only [directionalPosition, LinearMap.coe_mk, AddHom.coe_mk, latticeKet,
    bondCoordinate, bondDisplacement, map_sub, Complex.ofReal_sub] using
    Finsupp.lie_diagonalOperator_single_apply A
      (fun i => (direction (geometry.position i) : ℂ)) x y

end LatticeGeometry
