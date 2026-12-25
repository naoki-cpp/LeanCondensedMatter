import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SpecialUnitary
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix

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
private def cartesianIndex : InternalSpace.PauliAxis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

/-- Standard Cartesian basis vector in spin space corresponding to a Pauli-basis axis. -/
noncomputable def cartesianBasisVector (axis : InternalSpace.PauliAxis) : SpinSpace :=
  EuclideanSpace.single (cartesianIndex axis) 1

private def pauliComponent (component : SpinSpace) (axis : InternalSpace.PauliAxis) : ℝ :=
  component.ofLp (cartesianIndex axis)

open scoped Matrix.Norms.L2Operator

private noncomputable def spinorGenerator (component : SpinSpace) : InternalSpace.PauliMatrix :=
  (-Complex.I / 2 : ℂ) • InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ))

/-- Spinor rotations in the fundamental representation of SU(2).
The length of the axis vector scales the rotation angle. -/
noncomputable def spinRotation (component : SpinSpace) :
    Multiplicative ℝ →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun t := ⟨NormedSpace.exp ((t.toAdd : ℂ) • spinorGenerator component), by
    apply Matrix.exp_mem_specialUnitaryGroup_fin_two
    · have h := (InternalSpace.pauliCombination_ofReal_isHermitian
        (pauliComponent component)).isSelfAdjoint
      rw [skewAdjoint.mem_iff, spinorGenerator, star_smul, star_smul, h]
      simp [div_eq_mul_inv, neg_smul]
    · simp [spinorGenerator, Matrix.trace_smul]⟩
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

private noncomputable def pauliForm (ℏ : ℝ) :
    SpinSpace →ₗ[ℝ] InternalSpace.PauliMatrix :=
  ((((ℏ / 2 : ℝ) : ℂ) • InternalSpace.pauliCombination).restrictScalars ℝ).comp
    (LinearMap.pi fun axis =>
      Complex.ofRealCLM.toLinearMap.comp (EuclideanSpace.projₗ (cartesianIndex axis)))

private theorem spinGenerator_eq (ℏ : ℝ) (n : SpinSpace) :
    (Complex.I * (ℏ : ℂ)) • (spinRotation n).infinitesimalGenerator id
      (1 : InternalSpace.PauliMatrix) (spinRotation_derivative n).differentiableAt =
      pauliForm ℏ n := by
  unfold MonoidHom.infinitesimalGenerator
  simp only [id_eq, (spinRotation_derivative n).deriv, spinorGenerator, smul_smul]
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
  (pauliForm ℏ).copy (fun n => (Complex.I * (ℏ : ℂ)) •
    (spinRotation n).infinitesimalGenerator id (1 : InternalSpace.PauliMatrix)
      (spinRotation_derivative n).differentiableAt) (funext (spinGenerator_eq ℏ))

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
  rw [show spinMatrix ℏ n = pauliForm ℏ n from spinGenerator_eq ℏ n]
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
  rw [show spinMatrix ℏ component = pauliForm ℏ component from spinGenerator_eq ℏ component]
  have hscale : IsSelfAdjoint ((((ℏ / 2 : ℝ) : ℂ))) := by
    simp [isSelfAdjoint_iff]
  exact
    (InternalSpace.pauliCombination_ofReal_isHermitian
      (pauliComponent component)).smul hscale

end SpinHalf
end QuantumTheory
