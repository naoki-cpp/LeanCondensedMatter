import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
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

section Cartesian

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix

/-- The cross-product action of a Cartesian unit axis on three-component
vectors, in the standard oriented basis. This is the infinitesimal spatial
rotation, not a model-dependent orbital observable. -/
def cartesianRotationGenerator {R : Type*} [Ring R] (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) R :=
  ![
    !![0, 0, 0; 0, 0, -1; 0, 1, 0],
    !![0, 0, 1; 0, 0, 0; -1, 0, 0],
    !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  ] axis

/-- Spatial rotation generators are skew with respect to the Cartesian metric. -/
theorem cartesianRotationGenerator_transpose {R : Type*} [Ring R] (axis : Fin 3) :
    (cartesianRotationGenerator (R := R) axis).transpose =
      -cartesianRotationGenerator axis := by
  fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cartesianRotationGenerator, Matrix.transpose_apply]

/-- The cyclic basis bracket of the three-dimensional rotation algebra.
Antisymmetry supplies the reversed brackets. -/
theorem cartesianRotationGenerator_commutator {R : Type*} [CommRing R] (axis : Fin 3) :
    let G := cartesianRotationGenerator (R := R)
    G axis * G (axis + 1) - G (axis + 1) * G axis = G (axis + 2) := by
  dsimp
  fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cartesianRotationGenerator, Matrix.mul_apply, Fin.sum_univ_three]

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

/-- The physical generator of the full-angle Cartesian rotation, acting in
the vector (l = 1) representation. -/
theorem cartesianAngularMomentum_eq_rotationGenerator (ℏ : ℝ) (axis i j : Fin 3) :
    cartesianAngularMomentum ℏ axis i j =
      rotationGenerator ℏ (fun t => cartesianRotation axis t i j) := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).cos.ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).sin.ofReal_comp
  have hp : HasDerivAt (fun t : ℝ => 1 - (Real.cos t : ℂ)) 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub hc
    change HasDerivAt (fun t : ℝ => 1 - (Real.cos t : ℂ)) _ 0 at h
    simpa only [sub_zero] using h
  have h := ((hc.mul_const ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)).add
    (hs.mul_const (cartesianRotationGenerator (R := ℂ) axis i j))).add
    (hp.mul_const (if i = axis ∧ j = axis then 1 else 0))
  have hd : HasDerivAt (fun t => cartesianRotation axis t i j)
      (cartesianRotationGenerator (R := ℂ) axis i j) 0 := by
    change HasDerivAt (fun t => cartesianRotation axis t i j) _ 0 at h
    simpa only [zero_mul, one_mul, zero_add, add_zero] using h
  change (Complex.I * (ℏ : ℂ)) * cartesianRotationGenerator (R := ℂ) axis i j =
    rotationGenerator ℏ (fun t => cartesianRotation axis t i j)
  simp only [rotationGenerator, hd.deriv, smul_eq_mul]


/-- The Cartesian rotations are a fixed-axis one-parameter matrix action. -/
theorem cartesianRotation_add (axis : Fin 3) (t s : ℝ) :
    cartesianRotation axis (t + s) = cartesianRotation axis t * cartesianRotation axis s := by
  fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cartesianRotation, cartesianRotationGenerator, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply, Real.cos_add, Real.sin_add] <;> ring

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
    simp [cartesianRotation, cartesianRotationGenerator, Matrix.mulVec, dotProduct,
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
    simp [planarOrbitalMatrix, InternalSpace.pauliY, cartesianRotationGenerator]

theorem planarOrbitalMatrix_eq_rotationGenerator (i j : Fin 2) :
    planarOrbitalMatrix i j =
      rotationGenerator 1 (fun t => cartesianRotation 2 t i.castSucc j.castSucc) := by
  rw [← cartesianAngularMomentum_eq_rotationGenerator]
  change Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc =
    (Complex.I * ((1 : ℝ) : ℂ)) * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc
  simp

end Cartesian

end QuantumTheory
