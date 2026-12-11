import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import LeanCondensedMatter.Math.Analysis.ODE
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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

The scaled derivative identities are imported from `InfinitesimalGenerator`;
the commutator follows directly from bilinearity of the Lie bracket.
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
  (Complex.I * (ℏ : ℂ)) • cartesianRotationGenerator axis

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
      (Complex.I * (ℏ : ℂ)) • deriv (fun t => cartesianRotation axis t i j) 0 := by
  let G : Matrix (Fin 3) (Fin 3) ℂ := cartesianRotationGenerator axis
  simp only [cartesianRotation_eq_exponential]
  change (Complex.I * (ℏ : ℂ)) * G i j =
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) i j) 0
  rw [show (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) i j) =
    (fun t : ℝ => (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
      (NormedSpace.exp ((t : ℂ) • G))) from rfl,
    smul_deriv_exp, smul_eq_mul]; rfl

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
  change ⁅(Complex.I * (ℏ : ℂ)) • G axis,
    (Complex.I * (ℏ : ℂ)) • G (axis + 1)⁆ =
      (Complex.I * (ℏ : ℂ)) • ((Complex.I * (ℏ : ℂ)) • G (axis + 2))
  rw [smul_lie, lie_smul, h]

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
      (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun t => cartesianRotation 2 t i.castSucc j.castSucc) 0 := by
  rw [← cartesianAngularMomentum_eq_rotationGenerator]
  change Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc =
    (Complex.I * ((1 : ℝ) : ℂ)) * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc
  simp

/-! ## Quadrupolar directions of the Cartesian three-orbital representation

The compact real Lie algebra of traceless skew-Hermitian matrices splits
into real skew matrices and imaginary symmetric traceless matrices.
The latter directions generate orbital quadrupoles (the traceless part
of orbital angular position), not spatial rotations. The normalization
here is dimensionless, with the generator convention at ℏ = 1.

See Han et al., Phys. Rev. Lett. 134, 036305 (2025), and the spin-1
dipole/quadrupole SU(3) representation in Nat. Commun. 14, 3626 (2023),
doi:10.1038/s41467-023-39232-8.
-/

/-- Symmetric trace-free Cartesian tensor direction, multiplied by i
to give a candidate infinitesimal special-unitary action. -/
noncomputable def cartesianQuadrupoleDirection (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => Complex.I * ((1 / 2 : ℂ) *
    ((if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)) -
      (if i = j ∧ a = b then 1 / 3 else 0))

/-- The quadrupolar direction is skew-Hermitian. -/
theorem cartesianQuadrupoleDirection_conjTranspose (i j : Fin 3) :
    (cartesianQuadrupoleDirection i j).conjTranspose =
      -cartesianQuadrupoleDirection i j := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [cartesianQuadrupoleDirection, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.neg_apply]

/-- The scalar phase direction has been removed. -/
theorem cartesianQuadrupoleDirection_trace (i j : Fin 3) :
    Matrix.trace (cartesianQuadrupoleDirection i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cartesianQuadrupoleDirection, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Dimensionless orbital quadrupole, defined from the internal Lie direction
rather than from products of angular momentum. -/
noncomputable def cartesianOrbitalQuadrupole (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * ((1 : ℝ) : ℂ)) • cartesianQuadrupoleDirection i j

open scoped Matrix.Norms.L2Operator in
/-- The quadrupole is the physical infinitesimal generator of the
exponential of its internal direction. -/
theorem cartesianOrbitalQuadrupole_eq_generator (i j a b : Fin 3) :
    cartesianOrbitalQuadrupole i j a b =
      (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun t : ℝ =>
        (NormedSpace.exp ((t : ℂ) • cartesianQuadrupoleDirection i j)) a b) 0 := by
  let G := cartesianQuadrupoleDirection i j
  change (Complex.I * ((1 : ℝ) : ℂ)) * G a b =
    (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) a b) 0
  rw [show (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • G)) a b) =
    (fun t : ℝ => (Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap
      (NormedSpace.exp ((t : ℂ) • G))) from rfl,
    smul_deriv_exp, smul_eq_mul]; rfl

/-- The conventional traceless anticommutator is a realization of the
internal generator, not its defining equation. The angular momenta
are dimensionless; the Cartesian Casimir is 2. -/
theorem cartesianOrbitalQuadrupole_eq_angularMomentum (i j : Fin 3) :
    cartesianOrbitalQuadrupole i j =
      (1 / 2 : ℂ) • (cartesianAngularMomentum 1 i * cartesianAngularMomentum 1 j +
        cartesianAngularMomentum 1 j * cartesianAngularMomentum 1 i) -
      (if i = j then (2 / 3 : ℂ) else 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hI : Complex.I * Complex.I = -1 := by
    simpa only [pow_two] using Complex.I_sq
  -- Evaluate the product by the vector triple product before specializing indices.
  have hprod (u v a b : Fin 3) :
      (cartesianAngularMomentum 1 u * cartesianAngularMomentum 1 v) a b =
        -((Pi.single u (1 : ℂ) : Fin 3 → ℂ) b *
            (Pi.single v (1 : ℂ) : Fin 3 → ℂ) a -
          (Pi.single v (1 : ℂ) : Fin 3 → ℂ) u *
            (Pi.single b (1 : ℂ) : Fin 3 → ℂ) a) := by
    simp only [cartesianAngularMomentum, Complex.ofReal_one, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_smul, one_smul,
      Matrix.neg_apply, cartesianRotationGenerator]
    rw [← LinearMap.toMatrix'_mul, LinearMap.toMatrix'_apply]
    change -(crossProduct (Pi.single u (1 : ℂ))
      (crossProduct (Pi.single v 1) (Pi.single b 1)) a) = _
    simp only [cross_cross_eq_smul_sub_smul', dotProduct_single_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ext a b
  simp only [cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection,
    Complex.ofReal_one, mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.add_apply, hprod, Matrix.one_apply,
    ← mul_assoc, hI, neg_one_mul]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Pi.single_apply] <;> ring

/-- Entrywise real/imaginary decomposition of a traceless skew-Hermitian
Cartesian generator into the rotation and quadrupole sectors. This
statement does not yet identify the two sectors as irreducible modules. -/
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
  · intro i j
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

end Cartesian

end QuantumTheory
