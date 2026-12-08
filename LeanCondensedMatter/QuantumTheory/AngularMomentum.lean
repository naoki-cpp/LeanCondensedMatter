import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import LeanCondensedMatter.Math.Analysis.ODE
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli

set_option linter.style.header false

/-!
# Angular momentum from rotation generators

With the convention `U(t) = exp(-i t J / ℏ)`, angular momentum is
`i ℏ` times the infinitesimal rotation action. The same definition applies
to wavefunction evaluations, matrix entries, and differentiable vector
orbits. Differentiability is an explicit hypothesis; the totalized derivative
does not itself establish the existence of a physical generator.

The representation-independent construction and commutator law are imported
from `InfinitesimalGenerator`.
-/

namespace QuantumTheory

section Cartesian

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix

/-- The vector representation is Mathlib's cross product, expressed in the
standard basis. In particular the Cartesian generators need no separate
literal matrix definitions. -/
def cartesianRotationGenerator {R : Type*} [CommRing R] (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) R :=
  LinearMap.toMatrix' (crossProduct (Pi.single axis 1))

/-- The commutator of the cross-product endomorphisms is the action of the
cross product of their axes. This is Mathlib's Jacobi identity in matrix form. -/
theorem crossProduct_matrix_commutator {R : Type*} [CommRing R] (a b : Fin 3 → R) :
    LinearMap.toMatrix' (crossProduct a) * LinearMap.toMatrix' (crossProduct b) -
      LinearMap.toMatrix' (crossProduct b) * LinearMap.toMatrix' (crossProduct a) =
        LinearMap.toMatrix' (crossProduct (crossProduct a b)) := by
  rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, ← map_sub]
  apply congrArg (fun F : (Fin 3 → R) →ₗ[R] Fin 3 → R => LinearMap.toMatrix' F)
  apply LinearMap.ext
  intro v
  exact (cross_cross a b v).symm

/-- Skewness of the cross-product action, independent of the choice of axis. -/
theorem crossProduct_matrix_transpose {R : Type*} [CommRing R] (a : Fin 3 → R) :
    (LinearMap.toMatrix' (crossProduct a)).transpose =
      -LinearMap.toMatrix' (crossProduct a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, cross_apply, Matrix.transpose_apply]

/-- The cyclic basis bracket follows from the arbitrary-axis cross-product action. -/
theorem cartesianRotationGenerator_commutator {R : Type*} [CommRing R] (axis : Fin 3) :
    let G := cartesianRotationGenerator (R := R)
    G axis * G (axis + 1) - G (axis + 1) * G axis = G (axis + 2) := by
  dsimp only [cartesianRotationGenerator]
  rw [crossProduct_matrix_commutator]
  have h : crossProduct (Pi.single axis (1 : R)) (Pi.single (axis + 1) 1) =
      Pi.single (axis + 2) 1 := by
    fin_cases axis <;> funext i <;> fin_cases i <;> simp [cross_apply]
  rw [h]

/-- The cross-product action of a unit axis satisfies the cubic relation.
This follows from the vector triple product, not matrix entry multiplication. -/
theorem crossProduct_matrix_cube {R : Type*} [CommRing R]
    (a : Fin 3 → R) (ha : a ⬝ᵥ a = 1) :
    let G := LinearMap.toMatrix' (crossProduct a)
    G * (G * G) = -G := by
  dsimp only
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', map_neg]
  apply LinearMap.ext
  intro v
  change crossProduct a (crossProduct a (crossProduct a v)) = -crossProduct a v
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, ha, zero_smul, one_smul, zero_sub]

/-- Rodrigues rotation, expressed directly as the polynomial of its infinitesimal
generator. The axial projector is not an independent input. -/
noncomputable def cartesianRotation (axis : Fin 3) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let G := cartesianRotationGenerator (R := ℂ) axis
  1 + (Real.sin t : ℂ) • G + (1 - (Real.cos t : ℂ)) • (G * G)

/-- Dimensionful angular momentum on the Cartesian vector representation. -/
noncomputable def cartesianAngularMomentum (ℏ : ℝ) (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  generatorMap ℏ
    (LieHom.id : Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 3) (Fin 3) ℂ)
    (cartesianRotationGenerator axis)

open scoped Matrix.Norms.L2Operator in
/-- Rodrigues' formula is the exponential of the vector representation. -/
theorem cartesianRotation_eq_exponential (axis : Fin 3) (t : ℝ) :
    cartesianRotation axis t =
      NormedSpace.exp ((t : ℂ) • cartesianRotationGenerator (R := ℂ) axis) := by
  let G := cartesianRotationGenerator (R := ℂ) axis
  have hcube : G * (G * G) = -G :=
    crossProduct_matrix_cube (Pi.single axis 1) (by rw [single_one_dotProduct]; simp)
  exact (NormedSpace.exp_complex_smul_of_mul_cube_eq_neg G hcube t).symm

open scoped Matrix.Norms.L2Operator in
/-- The physical generator of the Cartesian exponential action. -/
theorem cartesianAngularMomentum_eq_rotationGenerator (ℏ : ℝ) (axis i j : Fin 3) :
    cartesianAngularMomentum ℏ axis i j =
      physicalGenerator ℏ (fun t => cartesianRotation axis t i j) := by
  let G : Matrix (Fin 3) (Fin 3) ℂ := cartesianRotationGenerator axis
  simp only [cartesianRotation_eq_exponential]
  change (Complex.I * (ℏ : ℂ)) * G i j =
    physicalGenerator ℏ (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) i j)
  rw [show (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) i j) =
    (fun t : ℝ => (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
      (NormedSpace.exp ((t : ℂ) • G))) from rfl,
    physicalGenerator_exp, smul_eq_mul] <;> rfl

open scoped Matrix.Norms.L2Operator in
/-- Fixed-axis composition is Mathlib's exponential law. -/
theorem cartesianRotation_add (axis : Fin 3) (t s : ℝ) :
    cartesianRotation axis (t + s) = cartesianRotation axis t * cartesianRotation axis s := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) :=
    .restrictScalars ℚ ℂ _
  let G := cartesianRotationGenerator (R := ℂ) axis
  simp only [cartesianRotation_eq_exponential, Complex.ofReal_add, add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl G).smul_left (t : ℂ)).smul_right (s : ℂ))

/-- Inverse rotations are transposes, by skewness of the generator. -/
theorem cartesianRotation_transpose (axis : Fin 3) (t : ℝ) :
    (cartesianRotation axis t).transpose = cartesianRotation axis (-t) := by
  simp [cartesianRotation, cartesianRotationGenerator, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, crossProduct_matrix_transpose, Real.sin_neg, Real.cos_neg, smul_neg, neg_smul]

/-- A radial envelope times a linear coordinate function, in any finite dimension. -/
def cartesianOrbitalFunction {n : Type*} [Fintype n]
    (radial : (n → ℂ) → ℂ) (c x : n → ℂ) : ℂ :=
  radial x * (c ⬝ᵥ x)

/-- Pullback of a radial-envelope linear function along a matrix induces the
transpose on its coefficients, in any finite dimension. -/
theorem cartesianOrbitalFunction_pullback {n : Type*} [Fintype n]
    (radial : (n → ℂ) → ℂ) (A : Matrix n n ℂ) (c x : n → ℂ)
    (hradial : radial (A.mulVec x) = radial x) :
    cartesianOrbitalFunction radial c (A.mulVec x) =
      cartesianOrbitalFunction radial (A.transpose.mulVec c) x := by
  unfold cartesianOrbitalFunction
  rw [hradial, dotProduct_comm (A.transpose.mulVec c) x, Matrix.dotProduct_transpose_mulVec]

/-- The vector rotation acts on the coefficients of the p-orbital subspace. -/
theorem cartesianOrbitalFunction_rotation (radial : (Fin 3 → ℂ) → ℂ)
    (axis : Fin 3) (t : ℝ) (c x : Fin 3 → ℂ)
    (hradial : radial ((cartesianRotation axis (-t)).mulVec x) = radial x) :
    cartesianOrbitalFunction radial c ((cartesianRotation axis (-t)).mulVec x) =
      cartesianOrbitalFunction radial ((cartesianRotation axis t).mulVec c) x := by
  simpa [cartesianRotation_transpose] using
    cartesianOrbitalFunction_pullback radial (cartesianRotation axis (-t)) c x hradial

/-- The physical Cartesian components inherit the cyclic rotation bracket. -/
theorem cartesianAngularMomentum_commutator (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis * cartesianAngularMomentum ℏ (axis + 1) -
      cartesianAngularMomentum ℏ (axis + 1) * cartesianAngularMomentum ℏ axis =
        (Complex.I * (ℏ : ℂ)) • cartesianAngularMomentum ℏ (axis + 2) := by
  let G := cartesianRotationGenerator (R := ℂ)
  have h : ⁅G axis, G (axis + 1)⁆ = G (axis + 2) :=
    cartesianRotationGenerator_commutator axis
  have hj := generatorMap_lie ℏ
    (LieHom.id : Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 3) (Fin 3) ℂ)
    (G axis) (G (axis + 1))
  rw [h] at hj
  exact hj

/-- The dimensionless orbital observable on the real p_x,p_y plane is
the restriction of the full-angle vector rotation, not the spinor generator
of a half-angle rotation. -/
def planarOrbitalMatrix : InternalSpace.PauliMatrix :=
  fun i j => Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc

/-- The full-angle restriction has the familiar Pauli-y matrix entries. -/
theorem planarOrbitalMatrix_eq_pauliY :
    planarOrbitalMatrix = InternalSpace.pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarOrbitalMatrix, InternalSpace.pauliY, cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply]

theorem planarOrbitalMatrix_eq_rotationGenerator (i j : Fin 2) :
    planarOrbitalMatrix i j =
      physicalGenerator 1 (fun t => cartesianRotation 2 t i.castSucc j.castSucc) := by
  rw [← cartesianAngularMomentum_eq_rotationGenerator]
  change Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc =
    (Complex.I * ((1 : ℝ) : ℂ)) * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc
  simp

end Cartesian

end QuantumTheory
