import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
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

/-- Real-linear spin-1/2 vector observable on spin space,
`S(n) = ℏ (n · σ) / 2`.

The Cartesian coordinates are consumed only inside this representation map; callers supply the
spin-space component vector itself. -/
noncomputable def spinMatrix (ℏ : ℝ) :
    SpinSpace →ₗ[ℝ] InternalSpace.PauliMatrix :=
  ((((ℏ / 2 : ℝ) : ℂ) • InternalSpace.pauliCombination).restrictScalars ℝ).comp
    (LinearMap.pi fun axis =>
      Complex.ofRealCLM.toLinearMap.comp (EuclideanSpace.projₗ (cartesianIndex axis)))

/-- The standard Cartesian spin-space basis is represented by the corresponding Pauli matrix. -/
theorem spinMatrix_cartesianBasisVector (ℏ : ℝ) (axis : InternalSpace.PauliAxis) :
    spinMatrix ℏ (cartesianBasisVector axis) =
      (((ℏ / 2 : ℝ) : ℂ)) • InternalSpace.pauliBasis axis := by
  change (((ℏ / 2 : ℝ) : ℂ)) •
      InternalSpace.pauliCombination (fun a => (pauliComponent (cartesianBasisVector axis) a : ℂ)) = _
  cases axis <;> simp [cartesianBasisVector, cartesianIndex, pauliComponent,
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
  have hscale : IsSelfAdjoint ((((ℏ / 2 : ℝ) : ℂ))) := by
    simp [isSelfAdjoint_iff]
  exact
    (InternalSpace.pauliCombination_ofReal_isHermitian
      (pauliComponent component)).smul hscale

open scoped Matrix.Norms.L2Operator

private noncomputable def spinorGenerator (component : SpinSpace) : InternalSpace.PauliMatrix :=
  (-Complex.I / 2 : ℂ) • InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ))

/-- Spinor rotations are the exponential of the spin-1/2 infinitesimal
action, independently of the dimensionful spin observable. For a unit axis
the angle is the physical rotation angle; for a nonunit vector its norm
rescales that angle. The full spinor phase is retained. -/
noncomputable def spinRotation (component : SpinSpace) (angle : ℝ) : InternalSpace.PauliMatrix :=
  NormedSpace.exp ((angle : ℂ) • spinorGenerator component)

/-- The spinor action is a one-parameter group for every spin-space vector. -/
theorem spinRotation_add (component : SpinSpace) (t s : ℝ) :
    spinRotation component (t + s) = spinRotation component t * spinRotation component s := by
  let +nondep : NormedAlgebra ℚ InternalSpace.PauliMatrix := .restrictScalars ℚ ℂ _
  rw [spinRotation, spinRotation, spinRotation, Complex.ofReal_add, add_smul,
    NormedSpace.exp_add_of_commute
      (((Commute.refl (spinorGenerator component)).smul_left (t : ℂ)).smul_right (s : ℂ))]

/-- The spin observable is the physical generator of the spinor action,
including arbitrary real angular speed. -/
theorem spinMatrix_eq_rotationDerivative
    (ℏ : ℝ) (component : SpinSpace) (speed : ℝ) (i j : Fin 2) :
    ((speed : ℂ) • spinMatrix ℏ component) i j =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => spinRotation component (t * speed) i j) 0 := by
  let G := spinorGenerator component
  have h (t : ℝ) : spinRotation component (t * speed) =
      NormedSpace.exp ((t : ℂ) • ((speed : ℂ) • G)) := by
    simp only [spinRotation, G, Complex.ofReal_mul, smul_smul]
  simp only [h]
  rw [show (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • ((speed : ℂ) • G))) i j) =
    (fun t : ℝ => (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
      (NormedSpace.exp ((t : ℂ) • ((speed : ℂ) • G)))) from rfl,
    smul_deriv_exp, smul_eq_mul]
  let σ := InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ))
  change (speed : ℂ) * (((ℏ / 2 : ℝ) : ℂ) * σ i j) =
    (Complex.I * (ℏ : ℂ)) * ((speed : ℂ) * ((-Complex.I / 2 : ℂ) * σ i j))
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end SpinHalf
end QuantumTheory
