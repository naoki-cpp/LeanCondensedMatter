import Mathlib.Tactic.Linarith
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CrossProduct

/-! # Coordinate rotation subgroups of SO(3)

The complex Cartesian rotation is the scalar extension of a real rotation.
The half-angle identity and orthogonality fix the sign of its determinant.
-/

namespace Matrix

open scoped Matrix

private noncomputable def realRotation (axis : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let G := cartesianRotationGenerator (R := ℝ) axis
  1 + Real.sin t • G + (1 - Real.cos t) • (G * G)

/-- Complexification sends each real infinitesimal rotation to its complex matrix. -/
theorem complexify_cartesianRotationGenerator (axis : Fin 3) :
    Complex.ofRealHom.mapMatrix (cartesianRotationGenerator (R := ℝ) axis) =
      cartesianRotationGenerator (R := ℂ) axis := by
  ext i j
  fin_cases i <;> simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Pi.single_apply, apply_ite Complex.ofReal]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The infinitesimal rotation about `v` in the real orthogonal Lie algebra.
Its action is the cross product with `v`, including the angular speed. -/
noncomputable def infinitesimalRotation :
    (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toLinearMap := LinearMap.codRestrict (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule
    (LinearMap.toMatrix'.toLinearMap.comp crossProduct)
    (fun v => (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (crossProduct_matrix_transpose v))
  invFun A := ![A.val 2 1, A.val 0 2, A.val 1 0]
  left_inv v := by
    change ![(LinearMap.toMatrix' (crossProduct v)) 2 1,
      (LinearMap.toMatrix' (crossProduct v)) 0 2, (LinearMap.toMatrix' (crossProduct v)) 1 0] = v
    funext i
    fin_cases i <;> simp [LinearMap.toMatrix'_apply, cross_apply]
  right_inv A := by
    have h := (LieAlgebra.Orthogonal.mem_so _ _ _).mp A.property
    have skew (i j : Fin 3) : A.val j i = -A.val i j :=
      congrArg (fun M => M i j) h
    have diag (i : Fin 3) : A.val i i = 0 := by
      linarith [skew i i]
    apply Subtype.ext
    change LinearMap.toMatrix' (crossProduct ![A.val 2 1, A.val 0 2, A.val 1 0]) = A.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, cross_apply, diag, skew 0 1, skew 1 2, skew 2 0]

/-- The oriented vector product gives the Lie bracket of infinitesimal rotations. -/
theorem lie_infinitesimalRotation (u v : Fin 3 → ℝ) :
    ⁅infinitesimalRotation u, infinitesimalRotation v⁆ =
      infinitesimalRotation (crossProduct u v) :=
  Subtype.ext (crossProduct_matrix_commutator u v)

private theorem complexify_realRotation (axis : Fin 3) (t : ℝ) :
    Complex.ofRealHom.mapMatrix (realRotation axis t) = cartesianRotation axis t := by
  have sm (a : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
      Complex.ofRealHom.mapMatrix (a • M) = (a : ℂ) • Complex.ofRealHom.mapMatrix M := by
    ext i j
    simp
  simp only [realRotation, cartesianRotation, map_add, map_one, sm, map_mul,
    complexify_cartesianRotationGenerator,
    Complex.ofReal_sub, Complex.ofReal_one]

private theorem complexify_injective :
    Function.Injective (Complex.ofRealHom.mapMatrix :
      Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

private theorem realRotation_orthogonal (axis : Fin 3) (t : ℝ) :
    realRotation axis t * (realRotation axis t)ᵀ = 1 := by
  apply complexify_injective
  rw [map_mul, map_one, show Complex.ofRealHom.mapMatrix (realRotation axis t)ᵀ =
    (Complex.ofRealHom.mapMatrix (realRotation axis t))ᵀ from rfl,
    complexify_realRotation, cartesianRotation_transpose, ← cartesianRotation_add]
  simp [cartesianRotation]

/-- The one-parameter subgroup about a coordinate axis of real three-space. -/
noncomputable def spatialRotation (axis : Fin 3) :
    Multiplicative ℝ →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun s := ⟨realRotation axis s.toAdd, by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨realRotation_orthogonal _ _, ?_⟩
    have half : realRotation axis s.toAdd =
        realRotation axis (s.toAdd / 2) * realRotation axis (s.toAdd / 2) := by
      apply complexify_injective
      rw [map_mul, complexify_realRotation, complexify_realRotation, ← cartesianRotation_add,
        add_halves]
    have hd := congrArg Matrix.det (realRotation_orthogonal axis (s.toAdd / 2))
    rw [det_mul, det_transpose, det_one] at hd
    rw [half, det_mul, hd]⟩
  map_one' := by
    apply Subtype.ext
    change realRotation axis 0 = 1
    simp [realRotation]
  map_mul' s t := by
    apply Subtype.ext
    change realRotation axis (s.toAdd + t.toAdd) = realRotation axis s.toAdd * realRotation axis t.toAdd
    apply complexify_injective
    simp only [map_mul, complexify_realRotation, cartesianRotation_add]

/-- Complexification of each real subgroup recovers Rodrigues' matrix. -/
theorem complexify_spatialRotation (axis : Fin 3) (t : ℝ) :
    Complex.ofRealHom.mapMatrix (spatialRotation axis (Multiplicative.ofAdd t)).val =
      cartesianRotation axis t :=
  complexify_realRotation axis t

end Matrix
