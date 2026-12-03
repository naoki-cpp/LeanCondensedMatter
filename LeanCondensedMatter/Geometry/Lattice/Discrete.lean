import LeanCondensedMatter.LinearAlgebra.Finsupp.Diagonal
import LeanCondensedMatter.LinearAlgebra.Finsupp.MatrixUnit
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Algebraic lattice geometry and locally finite operators

The free complex vector space on a discrete site type, its matrix units, locally finite hopping
model, bond operators, and local commutator identity do not depend on particle statistics.
The fermionic Fock-space `dGamma` implementation is a downstream specialization.
Site positions and real bond coordinates are likewise statistics-independent, and keep
their generic `LatticeGeometry` namespace and signatures below.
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

variable [DecidableEq Site]

/-- A row-and-column locally finite hopping model on an arbitrary discrete site type.

`column y` is the finitely supported vector `h |y⟩`. The finite set `incident x` contains `x` and
all sites `y` for which either matrix element `⟨x|h|y⟩` or `⟨y|h|x⟩` can be nonzero. -/
structure LocallyFiniteHopping (Site : Type*) [DecidableEq Site] where
  /-- The finitely supported image `h |y⟩` of every site ket. -/
  column : Site → (Site →₀ ℂ)
  /-- A finite set containing every site coupled to a given site in either orientation. -/
  incident : Site → Finset Site
  /-- Every site belongs to its own incident set. -/
  self_mem : ∀ x, x ∈ incident x
  /-- Both oriented matrix elements vanish outside the finite incident set. -/
  outside_incident : ∀ {x y}, y ∉ incident x → column y x = 0 ∧ column x y = 0

namespace LocallyFiniteHopping

/-- The algebraic one-particle hopping operator determined by its finitely supported columns. -/
noncomputable def operator (K : LocallyFiniteHopping Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  (Finsupp.lift ((Site →₀ ℂ)) ℂ Site) K.column

@[simp]
theorem operator_single (K : LocallyFiniteHopping Site) (x : Site) (c : ℂ) :
    K.operator (Finsupp.single x c) = c • K.column x := by
  simp [operator, Finsupp.lift_apply]

@[simp]
theorem operator_latticeKet (K : LocallyFiniteHopping Site) (x : Site) :
    K.operator (latticeKet x) = K.column x := by
  simp [latticeKet]

/-- Matrix element `⟨x|h|y⟩`, with `x` the target site and `y` the source site. -/
noncomputable def amplitude (K : LocallyFiniteHopping Site) (x y : Site) : ℂ :=
  K.column y x

@[simp]
theorem amplitude_eq (K : LocallyFiniteHopping Site) (x y : Site) :
    K.amplitude x y = K.column y x :=
  rfl

/-- A finite table of hopping amplitudes determines a locally finite hopping
operator. Its incident set contains the site and precisely the pairs with a
nonzero amplitude in at least one orientation. -/
noncomputable def ofFiniteAmplitudes [Fintype Site] (A : Site → Site → ℂ) :
    LocallyFiniteHopping Site := by
  classical
  exact {
    column := fun y => Finsupp.equivFunOnFinite.symm (fun x => A x y)
    incident := fun x => insert x (Finset.univ.filter (fun y => A x y ≠ 0 ∨ A y x ≠ 0))
    self_mem := by intro x; simp
    outside_incident := by
      intro x y hy
      have hxy : A x y = 0 := by
        by_contra h
        exact hy (by simp [h])
      have hyx : A y x = 0 := by
        by_contra h
        exact hy (by simp [h])
      simpa using And.intro hxy hyx }

@[simp]
theorem ofFiniteAmplitudes_column_apply [Fintype Site] (A : Site → Site → ℂ)
    (x y : Site) :
    (ofFiniteAmplitudes A).column y x = A x y := by
  classical
  simp [ofFiniteAmplitudes]

/-- A finite one-body operator is reconstructed by its canonical site-basis
matrix coefficients. -/
theorem operator_eq_sum_matrixUnit [Fintype Site] (K : LocallyFiniteHopping Site) :
    K.operator = ∑ x : Site, ∑ y : Site, K.amplitude x y • Finsupp.matrixUnit x y := by
  simpa only [operator_single, one_smul, amplitude_eq] using
    Finsupp.eq_sum_matrixUnit K.operator

/-- Coefficient-level Hermiticity of a lattice hopping model. -/
def HasHermitianAmplitudes (K : LocallyFiniteHopping Site) : Prop :=
  ∀ x y : Site, star (K.amplitude x y) = K.amplitude y x

/-- Outside the finite incident set, the incoming matrix element vanishes. -/
theorem amplitude_eq_zero_of_not_mem (K : LocallyFiniteHopping Site)
    {x y : Site} (hy : y ∉ K.incident x) :
    K.amplitude x y = 0 :=
  (K.outside_incident hy).1

/-- Outside the finite incident set, the outgoing matrix element also vanishes. -/
theorem amplitude_swap_eq_zero_of_not_mem (K : LocallyFiniteHopping Site)
    {x y : Site} (hy : y ∉ K.incident x) :
    K.amplitude y x = 0 :=
  (K.outside_incident hy).2

/-- The one-particle operator entering the oriented bond current from `x` to `y`:

`h_xy |x⟩⟨y| - h_yx |y⟩⟨x|`.
-/
noncomputable def bondOperator (K : LocallyFiniteHopping Site) (x y : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  K.amplitude x y • Finsupp.matrixUnit x y - K.amplitude y x • Finsupp.matrixUnit y x

/-- Reversing the bond orientation negates the one-particle bond operator. -/
theorem bondOperator_swap (K : LocallyFiniteHopping Site) (x y : Site) :
    K.bondOperator y x = -K.bondOperator x y := by
  simp [bondOperator]

/-- The local one-particle commutator is the negative finite sum of oriented bond operators. -/
theorem lie_siteProjector (K : LocallyFiniteHopping Site) (x : Site) :
    ⁅K.operator, siteProjector x⁆ =
      -∑ y ∈ K.incident x, K.bondOperator x y := by
  classical
  have hopP :
      K.operator.comp (siteProjector x) =
        ∑ y ∈ K.incident x, K.amplitude y x • Finsupp.matrixUnit y x := by
    apply Finsupp.basisSingleOne.ext
    intro z
    simp only [Finsupp.coe_basisSingleOne]
    ext i
    by_cases hz : z = x
    · subst z
      by_cases hi : i ∈ K.incident x
      · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi]
      · have hzero := (K.outside_incident hi).2
        simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi, hzero]
    · simp [LinearMap.comp_apply, LinearMap.sum_apply, Ne.symm hz]
  have hPop :
      (siteProjector x).comp K.operator =
        ∑ y ∈ K.incident x, K.amplitude x y • Finsupp.matrixUnit x y := by
    apply Finsupp.basisSingleOne.ext
    intro z
    simp only [Finsupp.coe_basisSingleOne]
    ext i
    by_cases hi : x = i
    · subst i
      by_cases hz : z ∈ K.incident x
      · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz]
      · have hzero := (K.outside_incident hz).1
        simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz, hzero]
    · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, hi]
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    hopP, hPop, bondOperator, Finset.sum_sub_distrib]
  abel

end LocallyFiniteHopping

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
    (K : LocallyFiniteHopping Site) (x y : Site) :
    ⁅K.operator, geometry.directionalPosition direction⁆ (latticeKet y) x =
      (geometry.bondCoordinate direction x y : ℂ) * K.amplitude x y := by
  change (K.operator (geometry.directionalPosition direction (latticeKet y)) -
    geometry.directionalPosition direction (K.operator (latticeKet y))) x = _
  rw [Finsupp.sub_apply, directionalPosition_latticeKet, map_smul,
    Finsupp.smul_apply, directionalPosition_apply, K.operator_latticeKet]
  change (direction (geometry.position y) : ℂ) * K.amplitude x y -
      (direction (geometry.position x) : ℂ) * K.amplitude x y = _
  rw [bondCoordinate, bondDisplacement, map_sub, Complex.ofReal_sub, sub_mul]

variable [Fintype Site]

/-- The position commutator equals the displacement-weighted sum of oriented
bond operators. The half removes the double counting of opposite orientations. -/
theorem lie_directionalPosition_eq_bondSum [DecidableEq Site]
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteHopping Site) :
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
    simp only [A, LocallyFiniteHopping.bondOperator, hswap, neg_smul,
      sub_eq_add_neg, smul_add, smul_neg]
  rw [hcomm]
  simp only [hbond, Finset.sum_add_distrib]
  rw [show (∑ x : Site, ∑ y : Site, A y x) = ∑ x : Site, ∑ y : Site, A x y
    from Finset.sum_comm, ← two_smul ℂ, smul_smul]
  norm_num


end LatticeGeometry
