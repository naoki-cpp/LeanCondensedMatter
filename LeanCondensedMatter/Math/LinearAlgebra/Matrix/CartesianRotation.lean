import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import LeanCondensedMatter.Math.Analysis.ODE.CubicGenerator
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option linter.style.header false

/-! # Cartesian rotation matrices

Cross-product generators, Rodrigues rotations, and real/imaginary decomposition of
traceless skew-Hermitian Cartesian matrices. No quantum-mechanical scale is needed.
-/

namespace Matrix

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
  exact congrArg LinearMap.toMatrix' (LinearMap.ext fun v => (cross_cross a b v).symm)

/-- Skewness of the cross-product action, independent of the choice of axis. -/
theorem crossProduct_matrix_transpose {R : Type*} [CommRing R] (a : Fin 3 → R) :
    (LinearMap.toMatrix' (crossProduct a)).transpose =
      -LinearMap.toMatrix' (crossProduct a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, cross_apply, Matrix.transpose_apply]

/-- Consecutive Cartesian basis vectors have the positively oriented cross product. -/
theorem crossProduct_single_cyclic {R : Type*} [CommRing R] (axis : Fin 3) :
    crossProduct (Pi.single axis (1 : R)) (Pi.single (axis + 1) 1) =
      Pi.single (axis + 2) 1 := by
  fin_cases axis <;> funext i <;> fin_cases i <;> simp [cross_apply]

/-- The cyclic basis bracket follows from the arbitrary-axis cross-product action. -/
theorem cartesianRotationGenerator_commutator {R : Type*} [CommRing R] (axis : Fin 3) :
    let G := cartesianRotationGenerator (R := R)
    G axis * G (axis + 1) - G (axis + 1) * G axis = G (axis + 2) := by
  dsimp only [cartesianRotationGenerator]
  rw [crossProduct_matrix_commutator, crossProduct_single_cyclic]

/-- The product of two cross-product matrices is a rank-one term minus a scalar matrix.
This is the vector triple-product identity with the outer factors in the order `b aᵀ`. -/
theorem crossProduct_matrix_mul {R : Type*} [CommRing R] (a b : Fin 3 → R) :
    LinearMap.toMatrix' (crossProduct a) * LinearMap.toMatrix' (crossProduct b) =
      vecMulVec b a - (b ⬝ᵥ a) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [← LinearMap.toMatrix'_mul]
  ext i j
  simp only [LinearMap.toMatrix'_apply, mul_apply_eq_comp, cross_cross_eq_smul_sub_smul',
    dotProduct_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
    vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, mul_comm (a j)]

/-- The cross-product action of a unit axis satisfies the cubic relation.
This follows from the vector triple product, not matrix entry multiplication. -/
theorem crossProduct_matrix_cube {R : Type*} [CommRing R]
    (a : Fin 3 → R) (ha : a ⬝ᵥ a = 1) :
    let G := LinearMap.toMatrix' (crossProduct a)
    G * (G * G) = -G := by
  dsimp only
  rw [crossProduct_matrix_mul, ha, one_smul, mul_sub, mul_one,
    mul_vecMulVec, LinearMap.toMatrix'_mulVec, cross_self, zero_vecMulVec, zero_sub]

/-- The quadratic Casimir for conjugation by Cartesian rotations, with
skew generators. Over ℝ or ℂ it kills scalars and separates alternating
from symmetric trace-free matrices without choosing bases in those spaces. -/
theorem cartesianRotationGenerator_casimir {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (∑ i, ⁅cartesianRotationGenerator (R := R) i, ⁅cartesianRotationGenerator (R := R) i, A⁆⁆) =
      (2 * A.trace) • (1 : Matrix (Fin 3) (Fin 3) R) - (4 : R) • A - (2 : R) • Aᵀ := by
  let G := cartesianRotationGenerator (R := R)
  have contract (X : Matrix (Fin 3) (Fin 3) R) :
      (∑ i, G i * X * G i) = Xᵀ - X.trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
        Matrix.mul_apply, Matrix.trace, Fin.sum_univ_three] <;> ring
  have squares : (∑ i, G i * G i) = (1 : Matrix (Fin 3) (Fin 3) R) - (3 : R) • 1 := by
    simpa using contract 1
  change (∑ i, ⁅G i, ⁅G i, A⁆⁆) = _
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc (G _) (G _), ← mul_assoc (G _) A, mul_assoc A,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, contract, squares]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  module

/-- Rodrigues rotation, expressed directly as the polynomial of its infinitesimal
generator. The axial projector is not an independent input. -/
noncomputable def cartesianRotation (axis : Fin 3) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let G := cartesianRotationGenerator (R := ℂ) axis
  1 + (Real.sin t : ℂ) • G + (1 - (Real.cos t : ℂ)) • (G * G)

/-- A rotation about a coordinate axis fixes the component along that axis. -/
theorem cartesianRotation_mulVec_axis (axis : Fin 3) (t : ℝ) (c : Fin 3 → ℂ) :
    (cartesianRotation axis t).mulVec c axis = c axis := by
  fin_cases axis <;>
    simp [cartesianRotation, cartesianRotationGenerator, LinearMap.toMatrix'_apply,
      cross_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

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

/-- Entrywise real/imaginary decomposition of a traceless skew-Hermitian
Cartesian generator into the rotation and quadrupole sectors. -/
theorem cartesianSpecialUnitaryDirection_decomposition
    (G : Matrix (Fin 3) (Fin 3) ℂ)
    (hG : G.conjTranspose = -G) (ht : Matrix.trace G = 0) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ,
      A.transpose = -A ∧ B.transpose = B ∧ Matrix.trace B = 0 ∧
        ∀ i j, G i j = (A i j : ℂ) + Complex.I * (B i j : ℂ) := by
  have h (i j : Fin 3) : star (G j i) = -G i j := by
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hG
  refine ⟨fun i j => (G i j).re, fun i j => (G i j).im, ?_, ?_, ?_, ?_⟩
  · ext i j
    change (G j i).re = -(G i j).re
    simpa [Complex.star_def] using congrArg Complex.re (h i j)
  · ext i j
    have hi := congrArg Complex.im (h i j)
    simp only [Complex.star_def, Complex.conj_im, Complex.neg_im] at hi
    exact neg_injective hi
  · change (∑ i : Fin 3, (G i i).im) = 0
    simpa [Matrix.trace, Fin.sum_univ_three] using congrArg Complex.im ht
  · exact fun i j => by rw [mul_comm Complex.I, Complex.re_add_im]

end Matrix
