import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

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
    SpinSpace →ₗ[ℝ] InternalSpace.PauliMatrix where
  toFun := fun component =>
    (((ℏ / 2 : ℝ) : ℂ)) •
      InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ))
  map_add' := by
    intro u v
    have hcoeff :
        (fun axis => (pauliComponent (u + v) axis : ℂ)) =
          (fun axis => (pauliComponent u axis : ℂ)) +
            (fun axis => (pauliComponent v axis : ℂ)) := by
      funext axis
      cases axis <;> simp [pauliComponent]
    rw [hcoeff, map_add, smul_add]
  map_smul' := by
    intro c u
    have hcoeff :
        (fun axis => (pauliComponent (c • u) axis : ℂ)) =
          (c : ℂ) • (fun axis => (pauliComponent u axis : ℂ)) := by
      funext axis
      cases axis <;> simp [pauliComponent]
    rw [hcoeff, map_smul]
    ext i j
    simp
    ring


/-- The standard Cartesian spin-space basis is represented by the corresponding Pauli matrix. -/
theorem spinMatrix_cartesianBasisVector (ℏ : ℝ) (axis : InternalSpace.PauliAxis) :
    spinMatrix ℏ (cartesianBasisVector axis) =
      (((ℏ / 2 : ℝ) : ℂ)) • InternalSpace.pauliBasis axis := by
  cases axis <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinMatrix, cartesianBasisVector, cartesianIndex, pauliComponent,
      InternalSpace.pauliCombination_eq_components, InternalSpace.pauliBasis,
      InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ]

/-- Spin measured along any real spin-space vector is represented by a Hermitian matrix. -/
theorem spinMatrix_isHermitian (ℏ : ℝ) (component : SpinSpace) :
    (spinMatrix ℏ component).IsHermitian := by
  have hscale : IsSelfAdjoint ((((ℏ / 2 : ℝ) : ℂ))) := by
    simp [isSelfAdjoint_iff]
  exact
    (InternalSpace.pauliCombination_ofReal_isHermitian
      (pauliComponent component)).smul hscale

/-- The half-angle spinor rotation in axis-angle coordinates. For a unit axis this is the
standard spin-1/2 rotation, with the full spinor phase retained. It is specified independently
of the dimensionful spin observable. -/
noncomputable def spinRotation (component : SpinSpace) (angle : ℝ) : InternalSpace.PauliMatrix :=
  (Real.cos (angle / 2) : ℂ) • (1 : InternalSpace.PauliMatrix) +
    (-Complex.I * (Real.sin (angle / 2) : ℂ)) •
      InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ))

/-- The half-angle matrices compose additively for a unit Pauli axis, expressed by
the equivalent algebraic condition that its Pauli synthesis squares to the identity.
This is the fixed-axis one-parameter representation; no global parametrization of
SU(2) by axis-angle coordinates is required. -/
theorem spinRotation_add
    (component : SpinSpace)
    (hunit : InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ)) *
        InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ)) =
      (1 : InternalSpace.PauliMatrix)) (t s : ℝ) :
    spinRotation component (t + s) = spinRotation component t * spinRotation component s := by
  simp only [spinRotation, add_div, Real.cos_add, Real.sin_add, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hunit, smul_add, smul_smul]
  rw [show (-Complex.I * (Real.sin (s / 2) : ℂ)) *
        (-Complex.I * (Real.sin (t / 2) : ℂ)) =
      -((Real.sin (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) by
        calc
          _ = Complex.I ^ 2 * ((Real.sin (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) := by ring
          _ = _ := by rw [Complex.I_sq, neg_one_mul]]
  module

/-- Entrywise infinitesimal spinor rotation, allowing a real angular speed (in particular a
position-dependent angle evaluated at a fixed position). -/
private theorem hasDerivAt_spinRotation_entry_zero
    (component : SpinSpace) (speed : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => spinRotation component (t * speed) i j)
      ((-Complex.I * ((speed / 2 : ℝ) : ℂ)) *
        InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ)) i j) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t * speed / 2) (speed / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const speed).div_const 2
  have hc : HasDerivAt (fun t : ℝ => (Real.cos (t * speed / 2) : ℂ)) 0 0 := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_cos (0 * speed / 2)).comp 0 ht).ofReal_comp)
  have hs : HasDerivAt (fun t : ℝ => (Real.sin (t * speed / 2) : ℂ))
      ((speed / 2 : ℝ) : ℂ) 0 := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_sin (0 * speed / 2)).comp 0 ht).ofReal_comp)
  have h := (hc.mul_const ((1 : InternalSpace.PauliMatrix) i j)).add
    ((hs.const_mul (-Complex.I)).mul_const
      (InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ)) i j))
  change HasDerivAt (fun t : ℝ => spinRotation component (t * speed) i j) _ 0 at h
  simpa only [zero_mul, zero_add] using h

/-- The existing spin observable is the physical generator of the half-angle spinor
rotation, including an arbitrary local angular speed. This is an entrywise derivative,
not a construction of a global group representation or a Hilbert-space domain theorem. -/
theorem spinMatrix_eq_rotationDerivative
    (ℏ : ℝ) (component : SpinSpace) (speed : ℝ) (i j : Fin 2) :
    ((speed : ℂ) • spinMatrix ℏ component) i j =
      Complex.I * (ℏ : ℂ) * deriv (fun t : ℝ => spinRotation component (t * speed) i j) 0 := by
  rw [(hasDerivAt_spinRotation_entry_zero component speed i j).deriv]
  change (speed : ℂ) * (((ℏ / 2 : ℝ) : ℂ) *
    InternalSpace.pauliCombination (fun axis => (pauliComponent component axis : ℂ)) i j) = _
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end SpinHalf
end QuantumTheory
