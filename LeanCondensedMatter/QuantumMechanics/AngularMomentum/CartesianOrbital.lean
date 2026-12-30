import LeanCondensedMatter.Math.RingTheory.HarmonicQuadratic
import LeanCondensedMatter.Math.RingTheory.HarmonicRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.HarmonicOrbital
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.LieRepresentation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import Mathlib.RepresentationTheory.Basic
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Angular momentum from rotation generators

The Cartesian matrix and the pullback on p orbitals have the same generator.
The matrix exponential supplies differentiability. The envelope only needs
to be invariant along the rotation orbit of the evaluation point.
-/

namespace QuantumTheory

section Cartesian

open scoped Matrix
open Matrix MvPolynomial

/-- Spatial rotations act unitarily on the three complex p-orbital coefficients. -/
noncomputable def cartesianOrbitalRepresentation :
    Representation ℂ (specialOrthogonalGroup (Fin 3) ℝ) (Fin 3 → ℂ) :=
  (LinearEquiv.conjAlgEquiv ℂ linearHarmonicEquiv.symm).toAlgHom.toMonoidHom.comp
    (harmonicRepresentation (Fin 3) 1)

theorem cartesianOrbitalRepresentation_apply (g : specialOrthogonalGroup (Fin 3) ℝ)
    (c : Fin 3 → ℂ) :
    cartesianOrbitalRepresentation g c = Complex.ofRealHom.mapMatrix g.val *ᵥ c := by
  apply linearHarmonicEquiv.injective
  change linearHarmonicEquiv (linearHarmonicEquiv.symm
    (harmonicRepresentation (Fin 3) 1 g (linearHarmonicEquiv c))) = _
  rw [LinearEquiv.apply_symm_apply]
  symm
  apply harmonic_ext
  intro x
  rw [eval_harmonicRepresentation]
  change eval x (linearForm (Complex.ofRealHom.mapMatrix g.val *ᵥ c)) =
    eval ((Complex.ofRealHom.mapMatrix g.val)ᵀ *ᵥ x) (linearForm c)
  rw [eval_linearForm, eval_linearForm, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Orthogonality of real rotations gives unitarity in the complex Cartesian basis. -/
theorem cartesianOrbitalRepresentation_unitary (R : specialOrthogonalGroup (Fin 3) ℝ) :
    LinearMap.toMatrix' (cartesianOrbitalRepresentation R) ∈ unitaryGroup (Fin 3) ℂ := by
  rw [show cartesianOrbitalRepresentation R = Matrix.toLin' (Complex.ofRealHom.mapMatrix R.val) from
    LinearMap.ext (cartesianOrbitalRepresentation_apply R)]
  rw [LinearMap.toMatrix'_toLin', mem_unitaryGroup_iff]
  have hs : star (Complex.ofRealHom.mapMatrix R.val) = Complex.ofRealHom.mapMatrix R.valᵀ := by
    ext i j
    simp
  rw [hs, ← map_mul, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp R.property.1, map_one]

/-- Evaluate the degree-one generator on the Cartesian basis. -/
noncomputable def cartesianAngularMomentum (ℏ : ℝ) (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => eval (Pi.single i 1) (harmonicAngularMomentum 1 ℏ axis (linearHarmonicEquiv (Pi.single j 1))).val

theorem cartesianAngularMomentum_eq (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis =
      (Complex.I * (ℏ : ℂ)) • cartesianRotationGenerator axis := by
  ext i j
  rw [cartesianAngularMomentum, harmonicAngularMomentum_eq]
  change _ • (_ ⬝ᵥ _ *ᵥ (fun k => eval _ (pderiv k (linearForm (Pi.single j (1 : ℂ)))))) = _
  simp [pderiv_linearForm]

open scoped Matrix.Norms.L2Operator in
theorem hasDerivAt_cartesianRotation_apply (axis i j : Fin 3) :
    HasDerivAt (fun t => cartesianRotation axis t i j)
      (cartesianRotationGenerator (R := ℂ) axis i j) 0 := by
  simp only [cartesianRotation_eq_exponential]
  exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_exp_orbit_zero (cartesianRotationGenerator (R := ℂ) axis))

theorem cartesianAngularMomentum_eq_rotationGenerator (ℏ : ℝ) (axis i j : Fin 3) :
    cartesianAngularMomentum ℏ axis i j =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t => cartesianRotation axis t i j) 0 := by
  rw [(hasDerivAt_cartesianRotation_apply axis i j).deriv, cartesianAngularMomentum_eq]
  rfl

/-- In the real Cartesian basis the Hermitian angular momentum matrices are skew under
ordinary transposition, as required for spinless time reversal. -/
theorem transpose_cartesianAngularMomentum (ℏ : ℝ) (axis : Fin 3) :
    (cartesianAngularMomentum ℏ axis)ᵀ = -cartesianAngularMomentum ℏ axis := by
  rw [cartesianAngularMomentum_eq, transpose_smul, cartesianRotationGenerator,
    crossProduct_matrix_transpose, smul_neg]

/-- A radial envelope times a linear coordinate function, in any finite dimension. -/
def cartesianOrbitalFunction {n : Type*} [Fintype n]
    (radial : (n → ℂ) → ℂ) (c x : n → ℂ) : ℂ :=
  radial x * (c ⬝ᵥ x)

theorem cartesianOrbitalFunction_eq_eval (radial : (Fin 3 → ℂ) → ℂ) (c x : Fin 3 → ℂ) :
    cartesianOrbitalFunction radial c x =
      radial x * eval x (linearHarmonicEquiv c).val := by
  rw [cartesianOrbitalFunction, show (linearHarmonicEquiv c).val = linearForm c from rfl,
    eval_linearForm]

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

/-- Applying the angular momentum matrix to the coefficients gives the
pointwise generator of the inverse-rotation pullback on a p orbital. -/
theorem cartesianOrbitalFunction_angularMomentum (radial : (Fin 3 → ℂ) → ℂ)
    (ℏ : ℝ) (axis : Fin 3) (c x : Fin 3 → ℂ)
    (hinv : ∀ t : ℝ, radial ((cartesianRotation axis (-t)).mulVec x) = radial x) :
    cartesianOrbitalFunction radial ((cartesianAngularMomentum ℏ axis).mulVec c) x =
      (Complex.I * (ℏ : ℂ)) • deriv
        (fun t : ℝ => cartesianOrbitalFunction radial c ((cartesianRotation axis (-t)).mulVec x)) 0 := by
  have hd : HasDerivAt
      (fun t : ℝ => cartesianOrbitalFunction radial c ((cartesianRotation axis (-t)).mulVec x))
      (radial x * (x ⬝ᵥ cartesianRotationGenerator (R := ℂ) axis *ᵥ c)) 0 := by
    have h := hasDerivAt_harmonicRotation axis (linearHarmonicEquiv c) x
    change HasDerivAt (fun t : ℝ => eval x (harmonicRepresentation (Fin 3) 1
      (spatialRotation axis (Multiplicative.ofAdd t)) (linearHarmonicEquiv c)).val) _ _ at h
    simp only [eval_harmonicRepresentation, complexify_spatialRotation, cartesianRotation_transpose,
      show (linearHarmonicEquiv c).val = linearForm c from rfl,
      pderiv_linearForm, eval_C, eval_linearForm] at h
    rw [dotProduct_transpose_mulVec] at h
    simp only [cartesianOrbitalFunction, hinv]
    exact h.const_mul (radial x)
  rw [hd.deriv, cartesianOrbitalFunction, cartesianAngularMomentum_eq, smul_mulVec,
    smul_dotProduct, dotProduct_comm]
  simp only [smul_eq_mul]
  ring

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The vector representation restricted to the real orthogonal Lie algebra. -/
noncomputable def cartesianOrbitalLieRepresentation :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ Matrix (Fin 3) (Fin 3) ℂ :=
  ((Algebra.ofId ℝ ℂ).mapMatrix (m := Fin 3)).toLieHom.comp
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ).incl

/-- The derivative of the p-shell action agrees with the restricted Lie representation. -/
theorem cartesianAngularMomentum_eq_lieRepresentation (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis = (Complex.I * (ℏ : ℂ)) •
      cartesianOrbitalLieRepresentation (infinitesimalRotation (Pi.single axis 1)) := by
  rw [cartesianAngularMomentum_eq, ← complexify_cartesianRotationGenerator]
  rfl

/-- The physical Cartesian components inherit the cyclic rotation bracket. -/
theorem cartesianAngularMomentum_commutator (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis * cartesianAngularMomentum ℏ (axis + 1) -
      cartesianAngularMomentum ℏ (axis + 1) * cartesianAngularMomentum ℏ axis =
        (Complex.I * (ℏ : ℂ)) • cartesianAngularMomentum ℏ (axis + 2) := by
  have h := angularMomentum_commutator cartesianOrbitalLieRepresentation ℏ
    (Pi.single axis 1) (Pi.single (axis + 1) 1)
  simp only [cartesianAngularMomentum_eq_lieRepresentation]
  rw [crossProduct_single_cyclic] at h
  exact h

private theorem generator_entries (axis : Fin 3) :
    cartesianRotationGenerator (R := ℂ) axis =
      single (axis + 2) (axis + 1) 1 - single (axis + 1) (axis + 2) 1 := by
  ext i j
  fin_cases axis <;> fin_cases i <;> fin_cases j <;>
    simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply]

theorem cartesianAngularMomentum_isHermitian (ℏ : ℝ) (axis : Fin 3) :
    (cartesianAngularMomentum ℏ axis).IsHermitian := by
  rw [Matrix.IsHermitian, cartesianAngularMomentum_eq, generator_entries]
  simp [neg_smul, ← smul_neg]

/-- The quadratic Casimir on p-orbital coefficients has eigenvalue 2ℏ². -/
theorem sum_cartesianAngularMomentum_sq (ℏ : ℝ) :
    ∑ axis, cartesianAngularMomentum ℏ axis ^ 2 =
      (2 * (ℏ : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  simp only [cartesianAngularMomentum_eq, smul_pow, mul_pow, Complex.I_sq]
  simp only [sq, cartesianRotationGenerator, crossProduct_matrix_mul,
    dotProduct_single_one, Pi.single_eq_same, one_smul, ← Matrix.single_eq_single_vecMulVec_single]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Matrix.sum_single_one, Fin.sum_univ_three]
  module

/-- The dipole measures the imaginary part of the transverse coherence.
In particular, every real orbital density matrix has zero OAM. -/
theorem trace_mul_cartesianAngularMomentum {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsHermitian) (ℏ : ℝ) (axis : Fin 3) :
    (ρ * cartesianAngularMomentum ℏ axis).trace =
      ↑(2 * ℏ * (ρ (axis + 2) (axis + 1)).im) := by
  have hc := hρ.apply (axis + 1) (axis + 2)
  rw [Complex.star_def] at hc
  have hs := Complex.sub_conj (ρ (axis + 2) (axis + 1))
  rw [hc] at hs
  rw [trace_mul_comm, cartesianAngularMomentum_eq, generator_entries, Matrix.smul_mul, sub_mul, trace_smul,
    trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul, ← neg_sub, hs]
  apply Complex.ext <;> simp
  ring

/-- Rotations about z preserve the p_x,p_y plane. -/
theorem cartesianRotation_z_mulVec_two (t : ℝ) (c : Fin 3 → ℂ) :
    (cartesianRotation 2 t).mulVec c 2 = c 2 := by
  simp [cartesianRotation, cartesianRotationGenerator, LinearMap.toMatrix'_apply,
    cross_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

/-- Dimensionless orbital momentum restricted to the p_x,p_y plane. -/
noncomputable def planarOrbitalMatrix : InternalSpace.PauliMatrix :=
  (cartesianAngularMomentum 1 2).submatrix Fin.castSucc Fin.castSucc

/-- The full-angle restriction has the familiar Pauli-y matrix entries. -/
theorem planarOrbitalMatrix_eq_pauliY :
    planarOrbitalMatrix = InternalSpace.pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarOrbitalMatrix, cartesianAngularMomentum_eq, InternalSpace.pauliY, cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply]

end Cartesian

end QuantumTheory
