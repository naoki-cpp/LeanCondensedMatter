import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpatialRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpecialUnitary
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.LieRepresentation
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Spin 1/2 from the SU(2) action

The Pauli representation identifies infinitesimal rotations with traceless
skew-Hermitian matrices. Arbitrary real axes include the angular speed.
-/

namespace QuantumTheory
namespace SpinHalf

open InternalSpace

/-- Real three-dimensional spin-component space. Unit vectors may be interpreted as pure spin
polarization directions, but the linear space itself is the primitive API. -/
abbrev SpinSpace := EuclideanSpace ℝ (Fin 3)

/-- Coordinate of a Pauli axis in spin space. -/
def cartesianIndex (a : PauliAxis) : Fin 3 := pauliAxisComponent a 0 1 2

/-- Standard Cartesian basis vector in spin space corresponding to a Pauli-basis axis. -/
noncomputable def cartesianBasisVector (axis : PauliAxis) : SpinSpace :=
  EuclideanSpace.single (cartesianIndex axis) 1

open scoped Matrix.Norms.L2Operator

private noncomputable def spinorGenerator : SpinSpace →ₗ[ℝ] PauliMatrix :=
  (((-Complex.I / 2 : ℂ) • pauliCombination).restrictScalars ℝ).comp
    (LinearMap.pi fun a => Complex.ofRealCLM.toLinearMap.comp (EuclideanSpace.projₗ (cartesianIndex a)))

private theorem spinorGenerator_apply (n : SpinSpace) :
    spinorGenerator n = (-Complex.I / 2 : ℂ) • pauliCombination (fun a => (n (cartesianIndex a) : ℂ)) :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lie_spinorGenerator (u v : Fin 3 → ℝ) :
    ⁅spinorGenerator (WithLp.toLp 2 u), spinorGenerator (WithLp.toLp 2 v)⁆ =
      spinorGenerator (WithLp.toLp 2 (crossProduct u v)) := by
  let c (w : Fin 3 → ℝ) := fun a => (w (cartesianIndex a) : ℂ)
  have hc : pauliCross (c u) (c v) = c (crossProduct u v) := by
    funext a
    cases a <;> simp [c, pauliCross, pauliAxisComponent,
      cartesianIndex, cross_apply]
  simp only [spinorGenerator_apply]
  rw [smul_lie, lie_smul, LieRing.of_associative_ring_bracket,
    pauliCombination_commutator, hc, smul_smul, smul_smul]
  congr 1
  linear_combination (Complex.I / 2) * Complex.I_sq

/-- The infinitesimal spin representation. Finite rotations still act through SU(2). -/
noncomputable def spinLieRepresentation :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ PauliMatrix where
  toLinearMap := spinorGenerator.comp ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    Matrix.infinitesimalRotation.symm.toLinearMap)
  map_lie' := by
    intro A B
    let v := Matrix.infinitesimalRotation.symm
    have h : v ⁅A, B⁆ = crossProduct (v A) (v B) := by
      apply Matrix.infinitesimalRotation.injective
      simp [v, ← Matrix.lie_infinitesimalRotation]
    change spinorGenerator (WithLp.toLp 2 (v ⁅A, B⁆)) = _
    rw [h]
    exact (lie_spinorGenerator (v A) (v B)).symm

/-- The infinitesimal representation in the Pauli basis. -/
theorem spinLieRepresentation_rotation (v : Fin 3 → ℝ) :
    spinLieRepresentation (Matrix.infinitesimalRotation v) =
      (-Complex.I / 2 : ℂ) • pauliCombination (fun a => (v (cartesianIndex a) : ℂ)) := by
  change spinorGenerator (WithLp.toLp 2 (Matrix.infinitesimalRotation.symm
    (Matrix.infinitesimalRotation v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem spinorGenerator_properties (n : SpinSpace) :
    spinorGenerator n ∈ skewAdjoint _ ∧ (spinorGenerator n).trace = 0 := by
  rw [spinorGenerator_apply]
  refine ⟨?_, by simp [Matrix.trace_smul]⟩
  have h := (pauliCombination_ofReal_isHermitian (fun a => n (cartesianIndex a))).isSelfAdjoint
  rw [skewAdjoint.mem_iff, star_smul, h]
  simp [div_eq_mul_inv, neg_smul]

/-- The spin Lie representation identifies so(3) with exactly the traceless
skew-Hermitian matrices. This is a Lie algebra statement, with no descent of
the spinor group representation to SO(3). -/
theorem existsUnique_spinLieRepresentation_iff (A : PauliMatrix) :
    (∃! X, spinLieRepresentation X = A) ↔ A ∈ skewAdjoint _ ∧ A.trace = 0 := by
  constructor
  · rintro ⟨X, rfl, _⟩
    exact spinorGenerator_properties (WithLp.toLp 2 (Matrix.infinitesimalRotation.symm X))
  rintro ⟨hs, ht⟩
  let c := pauliVectorCoefficient A
  have him (a : PauliAxis) : (c a).re = 0 := by
    have ha := (pauliBasis_isHermitian a).isSelfAdjoint
    have h : star (pauliBasis a * A).trace = -(pauliBasis a * A).trace := by
      rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul,
        skewAdjoint.mem_iff.mp hs, ha, neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
    have he := congrArg Complex.re h
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at he
    simp only [c, pauliVectorCoefficient_eq_half_trace, Complex.div_ofNat_re]
    linarith
  rw [← Matrix.infinitesimalRotation.toEquiv.existsUnique_congr_right]
  simp only [LinearEquiv.coe_toEquiv, spinLieRepresentation_rotation, ← map_smul]
  have hA : pauliCombination c = A := by
    simpa [pauliScalarCoefficient_eq_half_trace, ht, c] using (eq_pauliAffine_coefficients A).symm
  have inj : Function.Injective pauliCombination :=
    pauliBasis_linearIndependent.fintypeLinearCombination_injective
  simp only [← hA, inj.eq_iff]
  refine ⟨![-2 * (c .x).im, -2 * (c .y).im, -2 * (c .z).im], ?_, ?_⟩
  · funext a
    cases a <;> apply Complex.ext <;>
      simp [cartesianIndex, pauliAxisComponent, him, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
  · intro w hw
    have h (a : PauliAxis) := congrArg Complex.im (congrFun hw a)
    simp [Complex.div_ofNat_re, Complex.div_ofNat_im] at h
    funext i
    fin_cases i <;> simp [← h, cartesianIndex, pauliAxisComponent] <;> ring

/-- Spinor rotations in the fundamental representation of SU(2).
The length of the axis vector scales the rotation angle. -/
noncomputable def spinRotation (component : SpinSpace) :
    Multiplicative ℝ →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun t := ⟨NormedSpace.exp ((t.toAdd : ℂ) • spinorGenerator component), by
    rw [Complex.coe_smul, ← map_smul]
    have h := spinorGenerator_properties (t.toAdd • component)
    exact Matrix.exp_mem_specialUnitaryGroup_fin_two h.1 h.2⟩
  map_one' := by
    apply Subtype.ext
    change NormedSpace.exp (((0 : ℝ) : ℂ) • spinorGenerator component) = 1
    simp
  map_mul' t s := by
    let +nondep : NormedAlgebra ℚ PauliMatrix := .restrictScalars ℚ ℂ _
    apply Subtype.ext
    change NormedSpace.exp (((t.toAdd + s.toAdd : ℝ) : ℂ) • spinorGenerator component) = _
    rw [Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (spinorGenerator component)).smul_left (t.toAdd : ℂ)).smul_right (s.toAdd : ℂ))

private theorem spinRotation_derivative (n : SpinSpace) :
    HasDerivAt (fun t : ℝ => spinRotation n (Multiplicative.ofAdd t) •
      (1 : PauliMatrix)) (spinorGenerator n) 0 := by
  change HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • spinorGenerator n) * 1) _ _
  simp only [mul_one]
  exact hasDerivAt_exp_orbit_zero _

/-- Differentiating the SU(2) action gives a real-linear spin observable. -/
noncomputable def spinMatrix (ℏ : ℝ) : SpinSpace →ₗ[ℝ] PauliMatrix :=
  ((Complex.I * (ℏ : ℂ)) • spinorGenerator).copy
    (fun n => physicalGenerator ℏ (spinRotation n) id (1 : PauliMatrix)
      (spinRotation_derivative n).differentiableAt)
    (funext fun n => congrArg ((Complex.I * (ℏ : ℂ)) • ·) (spinRotation_derivative n).deriv)

/-- The SU(2) derivative agrees with the scaled Lie representation. -/
theorem spinMatrix_eq_lieRepresentation (ℏ : ℝ) (n : SpinSpace) :
    spinMatrix ℏ n = (Complex.I * (ℏ : ℂ)) •
      spinLieRepresentation (Matrix.infinitesimalRotation n.ofLp) := by
  rw [spinMatrix, LinearMap.copy_eq, spinLieRepresentation_rotation]
  rfl

/-- Spin components obey the same arbitrary-axis commutator as orbital components. -/
theorem spinMatrix_commutator (ℏ : ℝ) (u v : SpinSpace) :
    ⁅spinMatrix ℏ u, spinMatrix ℏ v⁆ = (Complex.I * (ℏ : ℂ)) •
      spinMatrix ℏ (WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)) := by
  simp only [spinMatrix_eq_lieRepresentation]
  exact angularMomentum_commutator spinLieRepresentation ℏ u.ofLp v.ofLp

/-- At any real angular speed, the scaled derivative of the full spinor matrix
is the corresponding multiple of the spin observable. -/
theorem spinMatrix_eq_rotationDerivative (ℏ : ℝ) (n : SpinSpace) (speed : ℝ) :
    (speed : ℂ) • spinMatrix ℏ n =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ =>
        (spinRotation n (Multiplicative.ofAdd (speed * t))).val) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (spinRotation n (Multiplicative.ofAdd (speed * t))).val)
      (speed • spinorGenerator n) 0 := by
    have hs : HasDerivAt (fun t : ℝ => speed * t) speed 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul speed
    exact (hasDerivAt_exp_orbit_zero (spinorGenerator n)).scomp_of_eq 0 hs (mul_zero speed).symm
  have _hd : DifferentiableAt ℝ (fun t : ℝ =>
      (spinRotation n (Multiplicative.ofAdd (speed * t))).val) 0 := ⟨_, hd⟩
  rw [hd.deriv, spinMatrix, LinearMap.copy_eq, LinearMap.smul_apply, Complex.coe_smul, smul_comm]

/-- Pauli coordinates of the spin generator for any real component vector. -/
theorem spinMatrix_eq_pauliForm (ℏ : ℝ) (n : SpinSpace) :
    spinMatrix ℏ n = (((ℏ / 2 : ℝ) : ℂ)) •
      pauliCombination
        (fun a => pauliAxisComponent a (n 0 : ℂ) (n 1 : ℂ) (n 2 : ℂ)) := by
  rw [spinMatrix_eq_lieRepresentation, spinLieRepresentation_rotation, smul_smul]
  have h : (Complex.I * (ℏ : ℂ)) * (-Complex.I / 2) = ((ℏ / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(ℏ : ℂ) / 2) * Complex.I_sq
  rw [h]
  congr 2
  funext a
  cases a <;> rfl

/-- The standard Cartesian spin-space basis is represented by the corresponding Pauli matrix. -/
theorem spinMatrix_cartesianBasisVector (ℏ : ℝ) (axis : PauliAxis) :
    spinMatrix ℏ (cartesianBasisVector axis) =
      (((ℏ / 2 : ℝ) : ℂ)) • pauliBasis axis := by
  rw [spinMatrix_eq_pauliForm]
  cases axis <;> simp [cartesianBasisVector, cartesianIndex, pauliAxisComponent,
    pauliCombination_eq_components, pauliBasis]

/-- The quadratic Casimir of the spin-1/2 representation. -/
theorem sum_spinMatrix_sq (ℏ : ℝ) :
    ∑ a, spinMatrix ℏ (cartesianBasisVector a) ^ 2 =
      (3 * (ℏ : ℂ) ^ 2 / 4) • (1 : PauliMatrix) := by
  have hσ (a : PauliAxis) : pauliBasis a ^ 2 = 1 := by
    rw [sq, ← pauliCombination_single, pauliCombination_mul_self,
      dotProduct_single_one]
    simp
  simp only [spinMatrix_cartesianBasisVector, smul_pow, hσ, sum_pauliAxis,
    ← add_smul]
  congr 1
  push_cast
  ring

/-- Spin measured along any real spin-space vector is represented by a Hermitian matrix. -/
theorem spinMatrix_isHermitian (ℏ : ℝ) (component : SpinSpace) :
    (spinMatrix ℏ component).IsHermitian := by
  rw [spinMatrix, LinearMap.copy_eq, LinearMap.smul_apply,
    Matrix.isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, star_smul,
    skewAdjoint.mem_iff.mp (spinorGenerator_properties component).1]
  simp

end SpinHalf
end QuantumTheory
