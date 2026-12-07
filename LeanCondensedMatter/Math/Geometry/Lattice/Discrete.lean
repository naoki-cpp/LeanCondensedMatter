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

/-- Under affine site relabeling the translation cancels from each displacement.
The transformed directional functional is a pullback by the linear part. -/
theorem bondCoordinate_comp_sitePermutation
    (geometry : LatticeGeometry Site E) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry.position (e x) = L (geometry.position x) + a)
    (direction : E →ₗ[ℝ] ℝ) (x y : Site) :
    geometry.bondCoordinate (direction.comp L) x y =
      geometry.bondCoordinate direction (e x) (e y) := by
  simp [bondCoordinate, bondDisplacement, LinearMap.comp_apply, hposition, map_sub]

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


/-- Position commutators preserve matrix-entry covariance under an affine relabeling,
with the direction pulled back by the linear part. This can be iterated. -/
theorem lie_directionalPosition_entry_relabel
    (geometry : LatticeGeometry Site E) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry.position (e x) = L (geometry.position x) + a)
    (direction : E →ₗ[ℝ] ℝ) {A B : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)}
    (hentry : ∀ x y, B (latticeKet (e y)) (e x) = A (latticeKet y) x)
    (x y : Site) :
    ⁅B, geometry.directionalPosition direction⁆ (latticeKet (e y)) (e x) =
      ⁅A, geometry.directionalPosition (direction.comp L)⁆ (latticeKet y) x := by
  rw [geometry.lie_directionalPosition_latticeKet, geometry.lie_directionalPosition_latticeKet,
    geometry.bondCoordinate_comp_sitePermutation e L a hposition direction x y, hentry x y]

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
    simp only [latticeKet, LocallyFiniteOperator.operator_single, one_smul]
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
