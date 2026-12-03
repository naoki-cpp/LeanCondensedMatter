import LeanCondensedMatter.LinearAlgebra.Finsupp.MatrixUnit
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Row-and-column locally finite operators

Finite incident sets record locality of both orientations of the coefficient matrix.
No scalar field, inner product, geometry or finite index type is required.
-/

open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A row-and-column locally finite operator on a free module.

`column y` is the image of the `y`th coordinate basis vector. The finite set
`incident x` contains `x` and every index with a nonzero matrix entry in either orientation. -/
structure LocallyFiniteOperator (R Site : Type*) [CommSemiring R] [DecidableEq Site] where
  /-- The finitely supported image of each coordinate basis vector. -/
  column : Site → (Site →₀ R)
  /-- A finite set containing every index coupled to a given index in either orientation. -/
  incident : Site → Finset Site
  /-- Every index belongs to its own incident set. -/
  self_mem : ∀ x, x ∈ incident x
  /-- Both oriented matrix elements vanish outside the finite incident set. -/
  outside_incident : ∀ {x y}, y ∉ incident x → column y x = 0 ∧ column x y = 0

namespace LocallyFiniteOperator

section Semiring

variable {R Site : Type*} [CommSemiring R] [DecidableEq Site]

/-- The linear endomorphism determined by its finitely supported columns. -/
noncomputable def operator (K : LocallyFiniteOperator R Site) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  (Finsupp.lift ((Site →₀ R)) R Site) K.column

@[simp]
theorem operator_single (K : LocallyFiniteOperator R Site) (x : Site) (c : R) :
    K.operator (Finsupp.single x c) = c • K.column x := by
  simp [operator, Finsupp.lift_apply]

/-- Matrix entry, with `x` the target index and `y` the source index. -/
noncomputable def amplitude (K : LocallyFiniteOperator R Site) (x y : Site) : R :=
  K.column y x

@[simp]
theorem amplitude_eq (K : LocallyFiniteOperator R Site) (x y : Site) :
    K.amplitude x y = K.column y x :=
  rfl

/-- A finite matrix determines a locally finite operator. Its incident set contains the site and precisely the pairs with a
nonzero amplitude in at least one orientation. -/
noncomputable def ofFiniteAmplitudes [Fintype Site] (A : Site → Site → R) :
    LocallyFiniteOperator R Site := by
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
theorem ofFiniteAmplitudes_column_apply [Fintype Site] (A : Site → Site → R)
    (x y : Site) :
    (ofFiniteAmplitudes A).column y x = A x y := by
  classical
  simp [ofFiniteAmplitudes]

/-- A finite free-module operator is reconstructed by its coordinate matrix entries. -/
theorem operator_eq_sum_matrixUnit [Fintype Site] (K : LocallyFiniteOperator R Site) :
    K.operator = ∑ x : Site, ∑ y : Site, K.amplitude x y • Finsupp.matrixUnit x y := by
  simpa only [operator_single, one_smul, amplitude_eq] using
    Finsupp.eq_sum_matrixUnit K.operator

/-- Coefficient-level Hermiticity with respect to the scalar star. -/
def HasHermitianAmplitudes [Star R] (K : LocallyFiniteOperator R Site) : Prop :=
  ∀ x y : Site, star (K.amplitude x y) = K.amplitude y x

/-- Outside the finite incident set, the incoming matrix element vanishes. -/
theorem amplitude_eq_zero_of_not_mem (K : LocallyFiniteOperator R Site)
    {x y : Site} (hy : y ∉ K.incident x) :
    K.amplitude x y = 0 :=
  (K.outside_incident hy).1

/-- Outside the finite incident set, the outgoing matrix element also vanishes. -/
theorem amplitude_swap_eq_zero_of_not_mem (K : LocallyFiniteOperator R Site)
    {x y : Site} (hy : y ∉ K.incident x) :
    K.amplitude y x = 0 :=
  (K.outside_incident hy).2

end Semiring

section Ring

variable {R Site : Type*} [CommRing R] [DecidableEq Site]

/-- The antisymmetric pair of matrix elements at indices `x` and `y`:

`h_xy |x⟩⟨y| - h_yx |y⟩⟨x|`.
-/
noncomputable def bondOperator (K : LocallyFiniteOperator R Site) (x y : Site) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  K.amplitude x y • Finsupp.matrixUnit x y - K.amplitude y x • Finsupp.matrixUnit y x

/-- Reversing the bond orientation negates the one-particle bond operator. -/
theorem bondOperator_swap (K : LocallyFiniteOperator R Site) (x y : Site) :
    K.bondOperator y x = -K.bondOperator x y := by
  simp [bondOperator]

/-- The commutator with a diagonal matrix unit is the negative finite sum of antisymmetric pairs. -/
theorem lie_matrixUnit_self (K : LocallyFiniteOperator R Site) (x : Site) :
    ⁅K.operator, (Finsupp.matrixUnit (R := R) x x)⁆ =
      -∑ y ∈ K.incident x, K.bondOperator x y := by
  classical
  have hopP :
      K.operator.comp ((Finsupp.matrixUnit (R := R) x x)) =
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
      ((Finsupp.matrixUnit (R := R) x x)).comp K.operator =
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

end Ring

end LocallyFiniteOperator
