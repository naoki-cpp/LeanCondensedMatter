import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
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

/-!
# Spin-1/2 observables along spin-space components

This module gives the physical spin interpretation of the model-independent Pauli algebra.

Spin components form a real three-dimensional Euclidean vector space. The Pauli matrices enter
only when such a spin-space vector is represented on a two-level spin-1/2 Hilbert space.  Thus the internal Pauli basis is representation data, not the definition of
the polarization component vector itself.

The vector need not be normalized. Unit vectors represent pure polarization directions; arbitrary
vectors retain the linear structure needed for spin components and response tensors.
-/

namespace QuantumTheory
namespace SpinHalf

/-- Real three-dimensional spin-component space. Unit vectors may be interpreted as pure spin
polarization directions, but the linear space itself is the primitive API. -/
abbrev SpinSpace := EuclideanSpace ℝ (Fin 3)

/-- Cartesian coordinate index corresponding to one Pauli-basis axis. This is representation
convention data, not the definition of a spin direction. -/
def cartesianIndex : InternalSpace.PauliAxis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

/-- Standard Cartesian basis vector in spin space corresponding to a Pauli-basis axis. -/
noncomputable def cartesianBasisVector (axis : InternalSpace.PauliAxis) : SpinSpace :=
  EuclideanSpace.single (cartesianIndex axis) 1

private def pauliComponent (component : SpinSpace) (axis : InternalSpace.PauliAxis) : ℝ :=
  component.ofLp (cartesianIndex axis)

open scoped Matrix.Norms.L2Operator

private noncomputable def pauliSynthesis (z : ℂ) :
    SpinSpace →ₗ[ℝ] InternalSpace.PauliMatrix :=
  ((z • InternalSpace.pauliCombination).restrictScalars ℝ).comp
    (LinearMap.pi fun axis =>
      Complex.ofRealCLM.toLinearMap.comp (EuclideanSpace.projₗ (cartesianIndex axis)))

private noncomputable def spinorGenerator :=
  pauliSynthesis (-Complex.I / 2)

private theorem spinorGenerator_apply (n : SpinSpace) :
    spinorGenerator n = (-Complex.I / 2 : ℂ) •
      InternalSpace.pauliCombination (fun axis => (pauliComponent n axis : ℂ)) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lie_spinorGenerator (u v : Fin 3 → ℝ) :
    ⁅spinorGenerator (WithLp.toLp 2 u), spinorGenerator (WithLp.toLp 2 v)⁆ =
      spinorGenerator (WithLp.toLp 2 (crossProduct u v)) := by
  let c (w : Fin 3 → ℝ) := fun a => (pauliComponent (WithLp.toLp 2 w) a : ℂ)
  have hc : InternalSpace.pauliCross (c u) (c v) = c (crossProduct u v) := by
    funext a
    cases a <;> simp [c, InternalSpace.pauliCross, InternalSpace.pauliAxisComponent,
      pauliComponent, cartesianIndex, cross_apply]
  simp only [spinorGenerator_apply]
  rw [smul_lie, lie_smul, LieRing.of_associative_ring_bracket,
    InternalSpace.pauliCombination_commutator, hc, smul_smul, smul_smul]
  congr 1
  linear_combination (Complex.I / 2) * Complex.I_sq

private noncomputable def spinLieMap :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ] InternalSpace.PauliMatrix :=
  spinorGenerator.comp ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    Matrix.infinitesimalRotation.symm.toLinearMap)

private theorem spinLieMap_rotation (v : Fin 3 → ℝ) :
    spinLieMap (Matrix.infinitesimalRotation v) = spinorGenerator (WithLp.toLp 2 v) := by
  change spinorGenerator (WithLp.toLp 2 (Matrix.infinitesimalRotation.symm
    (Matrix.infinitesimalRotation v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The spin-half Lie representation sends the infinitesimal rotation about
`n` to `-i (n · σ) / 2`. The finite spinor action remains an SU(2) action. -/
noncomputable def spinLieRepresentation :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ InternalSpace.PauliMatrix where
  toLinearMap := spinLieMap
  map_lie' := by
    intro A B
    obtain ⟨u, rfl⟩ := Matrix.infinitesimalRotation.surjective A
    obtain ⟨v, rfl⟩ := Matrix.infinitesimalRotation.surjective B
    change spinLieMap ⁅_, _⁆ = ⁅spinLieMap _, spinLieMap _⁆
    rw [Matrix.lie_infinitesimalRotation, spinLieMap_rotation, spinLieMap_rotation, spinLieMap_rotation]
    exact (lie_spinorGenerator u v).symm

/-- The infinitesimal representation in the Pauli basis. -/
theorem spinLieRepresentation_rotation (v : Fin 3 → ℝ) :
    spinLieRepresentation (Matrix.infinitesimalRotation v) =
      (-Complex.I / 2 : ℂ) • InternalSpace.pauliCombination
        (fun a => (v (cartesianIndex a) : ℂ)) := by
  change spinLieMap _ = _
  rw [spinLieMap_rotation, spinorGenerator_apply]
  rfl

private theorem spinorGenerator_properties (n : SpinSpace) :
    spinorGenerator n ∈ skewAdjoint _ ∧ (spinorGenerator n).trace = 0 := by
  rw [spinorGenerator_apply]
  refine ⟨?_, by simp [Matrix.trace_smul]⟩
  have h := (InternalSpace.pauliCombination_ofReal_isHermitian (pauliComponent n)).isSelfAdjoint
  rw [skewAdjoint.mem_iff, star_smul, h]
  simp [div_eq_mul_inv, neg_smul]

open InternalSpace in
/-- The spin Lie representation identifies so(3) with exactly the traceless
skew-Hermitian matrices. This is a Lie algebra statement, with no descent of
the spinor group representation to SO(3). -/
theorem existsUnique_spinLieRepresentation_iff (A : PauliMatrix) :
    (∃! X, spinLieRepresentation X = A) ↔ A ∈ skewAdjoint _ ∧ A.trace = 0 := by
  constructor
  · rintro ⟨X, rfl, _⟩
    obtain ⟨v, rfl⟩ := Matrix.infinitesimalRotation.surjective X
    change spinLieMap _ ∈ skewAdjoint _ ∧ (spinLieMap _).trace = 0
    rw [spinLieMap_rotation]
    exact spinorGenerator_properties _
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
  let v : Fin 3 → ℝ := ![-2 * (c .x).im, -2 * (c .y).im, -2 * (c .z).im]
  refine ⟨Matrix.infinitesimalRotation v, ?_, ?_⟩
  · change spinLieRepresentation (Matrix.infinitesimalRotation v) = A
    rw [spinLieRepresentation_rotation, ← map_smul]
    have hv : (-Complex.I / 2 : ℂ) • (fun a => (v (cartesianIndex a) : ℂ)) = c := by
      funext a
      cases a <;> apply Complex.ext <;>
        simp [v, cartesianIndex, him, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
    rw [hv]
    simpa [pauliScalarCoefficient_eq_half_trace, ht, c] using (eq_pauliAffine_coefficients A).symm
  · intro X hX
    obtain ⟨w, rfl⟩ := Matrix.infinitesimalRotation.surjective X
    change spinLieRepresentation (Matrix.infinitesimalRotation w) = A at hX
    rw [spinLieRepresentation_rotation] at hX
    have hw (a : PauliAxis) : -2 * (c a).im = w (cartesianIndex a) := by
      simp only [c, ← hX, pauliVectorCoefficient_eq_half_trace, Matrix.mul_smul, Matrix.trace_smul,
        trace_pauliBasis_mul_pauliCombination, smul_eq_mul]
      simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    apply congrArg Matrix.infinitesimalRotation
    funext i
    fin_cases i
    · exact (hw .x).symm
    · exact (hw .y).symm
    · exact (hw .z).symm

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
    let +nondep : NormedAlgebra ℚ InternalSpace.PauliMatrix := .restrictScalars ℚ ℂ _
    apply Subtype.ext
    change NormedSpace.exp (((t.toAdd + s.toAdd : ℝ) : ℂ) • spinorGenerator component) = _
    rw [Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (spinorGenerator component)).smul_left (t.toAdd : ℂ)).smul_right (s.toAdd : ℂ))

private theorem spinRotation_derivative (n : SpinSpace) :
    HasDerivAt (fun t : ℝ => spinRotation n (Multiplicative.ofAdd t) •
      (1 : InternalSpace.PauliMatrix)) (spinorGenerator n) 0 := by
  change HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • spinorGenerator n) * 1) _ _
  simp only [mul_one]
  exact hasDerivAt_exp_orbit_zero _

private theorem spinGenerator_eq (ℏ : ℝ) (n : SpinSpace) :
    physicalGenerator ℏ (spinRotation n) id
      (1 : InternalSpace.PauliMatrix) (spinRotation_derivative n).differentiableAt =
      pauliSynthesis ((ℏ / 2 : ℝ) : ℂ) n := by
  unfold physicalGenerator MonoidHom.infinitesimalGenerator
  simp only [id_eq, (spinRotation_derivative n).deriv, spinorGenerator_apply, smul_smul]
  change _ = (((ℏ / 2 : ℝ) : ℂ)) •
    InternalSpace.pauliCombination (fun a => (pauliComponent n a : ℂ))
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The physical generator of the SU(2) action. Its Pauli formula supplies real linearity. -/
noncomputable def spinMatrix (ℏ : ℝ) :
    SpinSpace →ₗ[ℝ] InternalSpace.PauliMatrix :=
  (pauliSynthesis ((ℏ / 2 : ℝ) : ℂ)).copy (fun n => physicalGenerator ℏ (spinRotation n) id (1 : InternalSpace.PauliMatrix)
      (spinRotation_derivative n).differentiableAt) (funext (spinGenerator_eq ℏ))

/-- The SU(2) derivative and the scaled Lie representation give the same observable. -/
theorem spinMatrix_eq_lieRepresentation (ℏ : ℝ) (n : SpinSpace) :
    spinMatrix ℏ n = (Complex.I * (ℏ : ℂ)) •
      spinLieRepresentation (Matrix.infinitesimalRotation n.ofLp) := by
  change (Complex.I * (ℏ : ℂ)) • deriv
    (fun t : ℝ => spinRotation n (Multiplicative.ofAdd t) • (1 : InternalSpace.PauliMatrix)) 0 = _
  rw [(spinRotation_derivative n).deriv]
  exact congrArg ((Complex.I * (ℏ : ℂ)) • ·) (spinLieMap_rotation n.ofLp).symm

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
  let U := fun t : ℝ => (spinRotation n (Multiplicative.ofAdd t)).val
  change (speed : ℂ) • ((Complex.I * (ℏ : ℂ)) • deriv (fun t => U t * 1) 0) = _
  simp only [mul_one]
  rw [deriv_comp_mul_left speed U, mul_zero, Complex.coe_smul, smul_comm]

/-- Pauli coordinates of the spin generator for any real component vector. -/
theorem spinMatrix_eq_pauliForm (ℏ : ℝ) (n : SpinSpace) :
    spinMatrix ℏ n = (((ℏ / 2 : ℝ) : ℂ)) •
      InternalSpace.pauliCombination
        (fun a => InternalSpace.pauliAxisComponent a (n 0 : ℂ) (n 1 : ℂ) (n 2 : ℂ)) := by
  rw [show spinMatrix ℏ n = pauliSynthesis ((ℏ / 2 : ℝ) : ℂ) n from spinGenerator_eq ℏ n]
  change (((ℏ / 2 : ℝ) : ℂ)) • InternalSpace.pauliCombination (fun a => (pauliComponent n a : ℂ)) = _
  congr 2
  funext a
  cases a <;> rfl

/-- The standard Cartesian spin-space basis is represented by the corresponding Pauli matrix. -/
theorem spinMatrix_cartesianBasisVector (ℏ : ℝ) (axis : InternalSpace.PauliAxis) :
    spinMatrix ℏ (cartesianBasisVector axis) =
      (((ℏ / 2 : ℝ) : ℂ)) • InternalSpace.pauliBasis axis := by
  rw [spinMatrix_eq_pauliForm]
  cases axis <;> simp [cartesianBasisVector, cartesianIndex, InternalSpace.pauliAxisComponent,
    InternalSpace.pauliCombination_eq_components, InternalSpace.pauliBasis]

/-- The quadratic Casimir of the spin-1/2 representation. -/
theorem sum_spinMatrix_sq (ℏ : ℝ) :
    ∑ a, spinMatrix ℏ (cartesianBasisVector a) ^ 2 =
      (3 * (ℏ : ℂ) ^ 2 / 4) • (1 : InternalSpace.PauliMatrix) := by
  have hσ (a : InternalSpace.PauliAxis) : InternalSpace.pauliBasis a ^ 2 = 1 := by
    rw [sq, ← InternalSpace.pauliCombination_single, InternalSpace.pauliCombination_mul_self,
      dotProduct_single_one]
    simp
  simp only [spinMatrix_cartesianBasisVector, smul_pow, hσ, InternalSpace.sum_pauliAxis,
    ← add_smul]
  congr 1
  push_cast
  ring

/-- Spin measured along any real spin-space vector is represented by a Hermitian matrix. -/
theorem spinMatrix_isHermitian (ℏ : ℝ) (component : SpinSpace) :
    (spinMatrix ℏ component).IsHermitian := by
  rw [show spinMatrix ℏ component = pauliSynthesis ((ℏ / 2 : ℝ) : ℂ) component from spinGenerator_eq ℏ component]
  have hscale : IsSelfAdjoint ((((ℏ / 2 : ℝ) : ℂ))) := by
    simp [isSelfAdjoint_iff]
  exact
    (InternalSpace.pauliCombination_ofReal_isHermitian
      (pauliComponent component)).smul hscale

end SpinHalf
end QuantumTheory
