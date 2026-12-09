import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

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
`incident x` contains every index with a nonzero matrix entry in either orientation. -/
structure LocallyFiniteOperator (R Site : Type*) [CommSemiring R] [DecidableEq Site] where
  /-- The finitely supported image of each coordinate basis vector. -/
  column : Site → (Site →₀ R)
  /-- A finite set containing every index coupled to a given index in either orientation. -/
  incident : Site → Finset Site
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
noncomputable abbrev amplitude (K : LocallyFiniteOperator R Site) (x y : Site) : R :=
  K.column y x

/-- A finite matrix determines a locally finite operator with its nonzero incident support. -/
noncomputable def ofFiniteAmplitudes [Fintype Site] (A : Site → Site → R) :
    LocallyFiniteOperator R Site := by
  classical
  exact {
    column := fun y => Finsupp.equivFunOnFinite.symm (fun x => A x y)
    incident := fun x => Finset.univ.filter (fun y => A x y ≠ 0 ∨ A y x ≠ 0)
    outside_incident := by
      intro x y hy
      simpa using (show A x y = 0 ∧ A y x = 0 by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] using hy) }

@[simp]
theorem ofFiniteAmplitudes_column_apply [Fintype Site] (A : Site → Site → R)
    (x y : Site) :
    (ofFiniteAmplitudes A).column y x = A x y := by
  classical
  simp [ofFiniteAmplitudes]

/-- Coefficient-level Hermiticity with respect to the scalar star. -/
def HasHermitianAmplitudes [Star R] (K : LocallyFiniteOperator R Site) : Prop :=
  ∀ x y : Site, star (K.amplitude x y) = K.amplitude y x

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
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    bondOperator, Finset.sum_sub_distrib, neg_sub]
  apply Finsupp.basisSingleOne.ext
  intro z
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp only [LinearMap.sub_apply, Finsupp.sub_apply]
  congr 1
  · by_cases hz : z = x
    · subst z
      by_cases hi : i ∈ K.incident x
      · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi]
      · have hzero := (K.outside_incident hi).2
        simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi, hzero]
    · simp [LinearMap.comp_apply, LinearMap.sum_apply, Ne.symm hz]
  · by_cases hi : x = i
    · subst i
      by_cases hz : z ∈ K.incident x
      · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz]
      · have hzero := (K.outside_incident hz).1
        simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz, hzero]
    · simp [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, hi]


end Ring


/-- A diagonal test commutator is the bond flux evaluated on differences of the test
values. No geometric positions or physical parameters occur in this identity. -/
theorem lie_diagonalOperator_eq_bondSum {R Site : Type*}
    [Field R] [NeZero (2 : R)] [DecidableEq Site] [Fintype Site]
    (K : LocallyFiniteOperator R Site) (f : Site → R) :
    ⁅K.operator, Finsupp.diagonalOperator f⁆ =
      (2 : R)⁻¹ • ∑ x : Site, ∑ y : Site, (f y - f x) • K.bondOperator x y := by
  let A (x y : Site) : (Site →₀ R) →ₗ[R] (Site →₀ R) :=
    (f y - f x) • (K.amplitude x y • Finsupp.matrixUnit x y)
  have hcomm : ⁅K.operator, Finsupp.diagonalOperator f⁆ =
      ∑ x : Site, ∑ y : Site, A x y := by
    rw [Finsupp.eq_sum_matrixUnit ⁅K.operator, Finsupp.diagonalOperator f⁆]
    simp only [Finsupp.lie_diagonalOperator_single_apply, operator_single, one_smul,
      A, smul_smul]
  have hbond (x y : Site) :
      (f y - f x) • K.bondOperator x y = A x y + A y x := by
    have hswap : f x - f y = -(f y - f x) := (neg_sub _ _).symm
    dsimp only [A, bondOperator]
    rw [hswap, neg_smul, smul_sub]
    exact sub_eq_add_neg _ _
  rw [hcomm]
  simp only [hbond, Finset.sum_add_distrib]
  rw [show (∑ x : Site, ∑ y : Site, A y x) = ∑ x : Site, ∑ y : Site, A x y
    from Finset.sum_comm, ← two_smul R, smul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : R)), one_smul]

end LocallyFiniteOperator
