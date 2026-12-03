import LeanCondensedMatter.LinearAlgebra.Finsupp.Diagonal
import LeanCondensedMatter.LinearAlgebra.Finsupp.LocallyFiniteOperator
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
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

/-- The one-particle projector `|x⟩⟨x|` onto a lattice site. -/
noncomputable def siteProjector (x : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  Finsupp.matrixUnit x x

@[simp]
theorem siteProjector_apply (x : Site) (ψ : (Site →₀ ℂ)) :
    siteProjector x ψ = Finsupp.single x (ψ x) := by
  exact Finsupp.matrixUnit_apply x x ψ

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

/-- The real-space position component acts diagonally in the site basis.
The coordinate is supplied by the existing lattice geometry, not by a momentum label. -/
noncomputable def directionalPosition (geometry : LatticeGeometry Site E)
    (direction : E →ₗ[ℝ] ℝ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  Finsupp.diagonalOperator (fun x => (direction (geometry.position x) : ℂ))

/-- Position multiplies each site amplitude by its real spatial coordinate. -/
@[simp]
theorem directionalPosition_apply (geometry : LatticeGeometry Site E)
    (direction : E →ₗ[ℝ] ℝ) (ψ : Site →₀ ℂ) (x : Site) :
    geometry.directionalPosition direction ψ x =
      (direction (geometry.position x) : ℂ) * ψ x :=
  Finsupp.diagonalOperator_apply _ _ _

/-- Every localized site ket is an eigenvector of the position operator. -/
theorem directionalPosition_latticeKet (geometry : LatticeGeometry Site E)
    (direction : E →ₗ[ℝ] ℝ) (y : Site) :
    geometry.directionalPosition direction (latticeKet y) =
      (direction (geometry.position y) : ℂ) • latticeKet y :=
  Finsupp.diagonalOperator_single _ _

/-- The position commutator of the actual hopping operator has the oriented
bond displacement as its matrix-element multiplier:
`[H,X]_{xy} = (X_y - X_x) H_{xy}`.
Multiplying by `i/ℏ` gives the real-space Heisenberg velocity without
postulating a momentum-derivative/position identity. -/
theorem lie_directionalPosition_latticeKet [DecidableEq Site]
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (x y : Site) :
    ⁅K.operator, geometry.directionalPosition direction⁆ (latticeKet y) x =
      (geometry.bondCoordinate direction x y : ℂ) * K.amplitude x y := by
  simpa only [directionalPosition, latticeKet, bondCoordinate, bondDisplacement,
    map_sub, Complex.ofReal_sub, LocallyFiniteOperator.operator_single, one_smul,
    LocallyFiniteOperator.amplitude_eq] using
    Finsupp.lie_diagonalOperator_single_apply K.operator
      (fun i => (direction (geometry.position i) : ℂ)) x y

variable [Fintype Site]

/-- The position commutator equals the displacement-weighted sum of oriented
bond operators. The half removes the double counting of opposite orientations. -/
theorem lie_directionalPosition_eq_bondSum [DecidableEq Site]
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) :
    ⁅K.operator, geometry.directionalPosition direction⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (geometry.bondCoordinate direction x y : ℂ) • K.bondOperator x y := by
  let A (x y : Site) : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
    (geometry.bondCoordinate direction x y : ℂ) •
      (K.amplitude x y • Finsupp.matrixUnit x y)
  have hcomm : ⁅K.operator, geometry.directionalPosition direction⁆ =
      ∑ x : Site, ∑ y : Site, A x y := by
    rw [Finsupp.eq_sum_matrixUnit
      (⁅K.operator, geometry.directionalPosition direction⁆)]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change (⁅K.operator, geometry.directionalPosition direction⁆ (latticeKet y) x) •
      Finsupp.matrixUnit x y = A x y
    rw [lie_directionalPosition_latticeKet]
    exact (smul_smul (geometry.bondCoordinate direction x y : ℂ)
      (K.amplitude x y) (Finsupp.matrixUnit x y)).symm
  have hbond (x y : Site) :
      (geometry.bondCoordinate direction x y : ℂ) • K.bondOperator x y =
        A x y + A y x := by
    have hswap : (geometry.bondCoordinate direction y x : ℂ) =
        -(geometry.bondCoordinate direction x y : ℂ) := by
      simp [bondCoordinate, bondDisplacement, map_sub, Complex.ofReal_sub, neg_sub]
    simp only [A, LocallyFiniteOperator.bondOperator, hswap, neg_smul,
      sub_eq_add_neg, smul_add, smul_neg]
  rw [hcomm]
  simp only [hbond, Finset.sum_add_distrib]
  rw [show (∑ x : Site, ∑ y : Site, A y x) = ∑ x : Site, ∑ y : Site, A x y
    from Finset.sum_comm, ← two_smul ℂ, smul_smul]
  norm_num


end LatticeGeometry
