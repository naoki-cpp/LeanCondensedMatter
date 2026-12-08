import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import LeanCondensedMatter.Math.Analysis.ODE
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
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

For a complexified rotation Lie algebra, its differential representation
is a Lie homomorphism. Scaling it by `i ℏ` gives the angular momentum map
and its commutator law. Integrating a Lie algebra representation to a global
unitary group, proving strong differentiability on an operator domain, and
identifying a physical rotation symmetry of a Hamiltonian are separate tasks.
-/

namespace QuantumTheory

/-- Physical angular momentum evaluated on a rotation orbit at zero angle.
The orbit may be a matrix entry or the evaluation of a wavefunction. -/
noncomputable def rotationGenerator {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ) (orbit : ℝ → W) : W :=
  (Complex.I * (ℏ : ℂ)) • deriv orbit 0

/-- Scale the differential representation of the complexified rotation Lie
algebra to obtain the physical angular momentum map. -/
noncomputable def angularMomentumMap {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) : 𝔤 →ₗ[ℂ] A :=
  (Complex.I * (ℏ : ℂ)) • ρ.toLinearMap

/-- The angular momentum commutator follows from preservation of the Lie bracket
by the differential representation, independently of its matrix realization. -/
theorem angularMomentumMap_lie {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) (a b : 𝔤) :
    ⁅angularMomentumMap ℏ ρ a, angularMomentumMap ℏ ρ b⁆ =
      (Complex.I * (ℏ : ℂ)) • angularMomentumMap ℏ ρ ⁅a, b⁆ := by
  change ⁅(Complex.I * (ℏ : ℂ)) • ρ a, (Complex.I * (ℏ : ℂ)) • ρ b⁆ =
    (Complex.I * (ℏ : ℂ)) • ((Complex.I * (ℏ : ℂ)) • ρ ⁅a, b⁆)
  rw [smul_lie, lie_smul, ρ.map_lie]

/-- A differentiable realized rotation orbit identifies the algebraic angular
momentum with the geometric derivative. This permits pointwise realizations
without assuming an operator-norm differentiable rotation group. -/
theorem rotationGenerator_eq_angularMomentumMap {𝔤 A W : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) (a : 𝔤) (realize : A →ₗ[ℂ] W)
    (orbit : ℝ → W) (h : HasDerivAt orbit (realize (ρ a)) 0) :
    rotationGenerator ℏ orbit = realize (angularMomentumMap ℏ ρ a) := by
  change (Complex.I * (ℏ : ℂ)) • deriv orbit 0 =
    realize ((Complex.I * (ℏ : ℂ)) • ρ a)
  rw [h.deriv, map_smul]


/-- The product rule for physical rotation generators. Matrix entries of a
tensor-product action are a special case, so no separate entry API is needed. -/
theorem rotationGenerator_mul (ℏ : ℝ) {u v : ℝ → ℂ} {du dv : ℂ}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0) :
    rotationGenerator ℏ (fun t => u t * v t) =
      rotationGenerator ℏ u * v 0 + u 0 * rotationGenerator ℏ v := by
  have h := hu.mul hv
  change HasDerivAt (fun t => u t * v t) _ 0 at h
  simp only [rotationGenerator, smul_eq_mul, h.deriv, hu.deriv, hv.deriv]
  ring

/-- Commuting differential actions combine to a single Lie representation.
Its angular momentum and commutator are supplied by the general map API. -/
def commutingLieHomSum {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ρ τ : 𝔤 →ₗ⁅ℂ⁆ A) (h : ∀ a b, ⁅ρ a, τ b⁆ = 0) : 𝔤 →ₗ⁅ℂ⁆ A where
  toLinearMap := ρ.toLinearMap + τ.toLinearMap
  map_lie' := by
    intro a b
    change ρ ⁅a, b⁆ + τ ⁅a, b⁆ = ⁅ρ a + τ a, ρ b + τ b⁆
    have hz : ⁅τ a, ρ b⁆ = 0 := by
      rw [← lie_skew, h, neg_zero]
    simp only [ρ.map_lie, τ.map_lie, add_lie, lie_add, h, hz, add_zero, zero_add]


/-- A continuous linear realization of an exponential orbit has the physical
generator obtained by scaling the infinitesimal action. No matrix norm or
entrywise differentiation theorem is needed in the statement. -/
theorem rotationGenerator_exp {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (ℏ : ℝ) (G : A)
    (e : A →L[ℂ] ℂ) :
    rotationGenerator ℏ (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) =
      (Complex.I * (ℏ : ℂ)) * e G := by
  have hc := (hasDerivAt_exp_smul_const' G (0 : ℂ)).hasFDerivAt
  have he := e.hasFDerivAt.comp (0 : ℂ) hc
  have hr := (he.restrictScalars ℝ).comp (0 : ℝ) Complex.ofRealCLM.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) (e G) 0 := by
    simpa [Function.comp_def] using hr.hasDerivAt
  simp only [rotationGenerator, hd.deriv, smul_eq_mul]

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

/-- Spatial rotation generators are skew with respect to the Cartesian metric. -/
theorem cartesianRotationGenerator_transpose {R : Type*} [CommRing R] (axis : Fin 3) :
    (cartesianRotationGenerator (R := R) axis).transpose =
      -cartesianRotationGenerator axis := by
  fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Pi.single_apply, Matrix.transpose_apply]

/-- The cyclic basis bracket follows from the arbitrary-axis cross-product action. -/
theorem cartesianRotationGenerator_commutator {R : Type*} [CommRing R] (axis : Fin 3) :
    let G := cartesianRotationGenerator (R := R)
    G axis * G (axis + 1) - G (axis + 1) * G axis = G (axis + 2) := by
  dsimp only [cartesianRotationGenerator]
  rw [crossProduct_matrix_commutator]
  congr 1
  fin_cases axis <;> ext i <;> fin_cases i <;> simp [cross_apply, Pi.single_apply]

/-- Rodrigues rotation about a Cartesian axis acting on vector coefficients.
The last term leaves the axial component invariant. For a radial profile
times Cartesian coordinate functions (the real p-orbital subspace), this
is the coefficient action of the spatial inverse pullback. No radial
eigenfunction or atomic Hamiltonian is assumed. -/
noncomputable def cartesianRotation (axis : Fin 3) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (Real.cos t : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
    (Real.sin t : ℂ) * cartesianRotationGenerator (R := ℂ) axis i j +
    (1 - (Real.cos t : ℂ)) * (if i = axis ∧ j = axis then 1 else 0)

/-- Dimensionful angular momentum on the Cartesian vector representation. -/
noncomputable def cartesianAngularMomentum (ℏ : ℝ) (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  angularMomentumMap ℏ
    (LieHom.id : Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ Matrix (Fin 3) (Fin 3) ℂ)
    (cartesianRotationGenerator axis)

open scoped Matrix.Norms.L2Operator in
/-- Rodrigues' formula is the exponential of the vector representation.
The polynomial identity is a general Banach-algebra theorem. -/
theorem cartesianRotation_eq_exponential (axis : Fin 3) (t : ℝ) :
    cartesianRotation axis t =
      NormedSpace.exp ((t : ℂ) • cartesianRotationGenerator (R := ℂ) axis) := by
  let G := cartesianRotationGenerator (R := ℂ) axis
  let P : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => if i = axis ∧ j = axis then 1 else 0
  have hGG : G * G = P - 1 := by
    ext i j
    change ∑ k, G i k * G k j = P i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
    fin_cases axis <;> fin_cases i <;> fin_cases j <;>
      norm_num [G, P, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
        Pi.single_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hGP : G * P = 0 := by
    ext i j
    change ∑ k, G i k * P k j = 0
    fin_cases axis <;> fin_cases i <;> fin_cases j <;>
      simp [G, P, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
        Pi.single_apply, Fin.sum_univ_three]
  have hcube : G * (G * G) = -G := by rw [hGG, mul_sub, hGP, mul_one, zero_sub]
  let +nondep : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
    .restrictScalars ℝ ℂ _
  have h := NormedSpace.exp_smul_of_mul_cube_eq_neg G hcube t
  change cartesianRotation axis t = NormedSpace.exp ((t : ℂ) • G)
  rw [← RCLike.real_smul_eq_coe_smul (K := ℂ), h, hGG]
  ext i j
  change (Real.cos t : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
    (Real.sin t : ℂ) * G i j + (1 - (Real.cos t : ℂ)) * P i j = _
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The physical generator of the Cartesian exponential action. -/
theorem cartesianAngularMomentum_eq_rotationGenerator (ℏ : ℝ) (axis i j : Fin 3) :
    cartesianAngularMomentum ℏ axis i j =
      rotationGenerator ℏ (fun t => cartesianRotation axis t i j) := by
  simp only [cartesianRotation_eq_exponential]
  change (Complex.I * (ℏ : ℂ)) * cartesianRotationGenerator (R := ℂ) axis i j = _
  exact (rotationGenerator_exp ℏ _ (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap).symm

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

/-- A radial envelope times a linear coordinate function. On real spatial
points this is the Cartesian p-orbital ansatz, without assuming any particular
atomic radial equation or normalization. -/
def cartesianOrbitalFunction (radial : (Fin 3 → ℂ) → ℂ) (c x : Fin 3 → ℂ) : ℂ :=
  radial x * ∑ i, c i * x i

/-- Inverse spatial pullback acts on the coefficient vector by the forward
rotation whenever the envelope is invariant. Thus the vector rotation is
the action on this orbital subspace, rather than an assigned internal label. -/
theorem cartesianOrbitalFunction_rotation (radial : (Fin 3 → ℂ) → ℂ)
    (axis : Fin 3) (t : ℝ) (c x : Fin 3 → ℂ)
    (hradial : radial ((cartesianRotation axis (-t)).mulVec x) = radial x) :
    cartesianOrbitalFunction radial c ((cartesianRotation axis (-t)).mulVec x) =
      cartesianOrbitalFunction radial ((cartesianRotation axis t).mulVec c) x := by
  unfold cartesianOrbitalFunction
  rw [hradial]
  congr 1
  fin_cases axis <;>
    simp [cartesianRotation, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Pi.single_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.one_apply] <;> ring

/-- The physical Cartesian components inherit the cyclic rotation bracket. -/
theorem cartesianAngularMomentum_commutator (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis * cartesianAngularMomentum ℏ (axis + 1) -
      cartesianAngularMomentum ℏ (axis + 1) * cartesianAngularMomentum ℏ axis =
        (Complex.I * (ℏ : ℂ)) • cartesianAngularMomentum ℏ (axis + 2) := by
  let G := cartesianRotationGenerator (R := ℂ)
  have h : ⁅G axis, G (axis + 1)⁆ = G (axis + 2) :=
    cartesianRotationGenerator_commutator axis
  have hj := angularMomentumMap_lie ℏ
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
      LinearMap.toMatrix'_apply, cross_apply, Pi.single_apply]

theorem planarOrbitalMatrix_eq_rotationGenerator (i j : Fin 2) :
    planarOrbitalMatrix i j =
      rotationGenerator 1 (fun t => cartesianRotation 2 t i.castSucc j.castSucc) := by
  rw [← cartesianAngularMomentum_eq_rotationGenerator]
  change Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc =
    (Complex.I * ((1 : ℝ) : ℂ)) * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc
  simp

end Cartesian

end QuantumTheory
