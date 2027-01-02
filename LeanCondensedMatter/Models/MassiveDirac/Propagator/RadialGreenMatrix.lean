import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Radial Dirac Green matrix and its Pauli minors

The scalar value and the first radial moment enter independently. The algebra
applies to complex energies and masses on either causal branch.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open InternalSpace in
/-- Dirac Green matrix on the signed radial axis for the positive Fourier phase.
At finite cutoff, F₀ and F₁ are the scalar Green function and its radial derivative.
Taking their values separately also admits independently proved boundary moments. -/
def radialDiracGreenMatrix (z M : ℂ) (v hbar : ℝ) (F₀ F₁ : ℂ) : PauliMatrix :=
  (z * F₀) • (1 : PauliMatrix) +
    (-Complex.I * ((hbar * v : ℝ) : ℂ) * F₁) • pauliX + (M * F₀) • pauliZ

open InternalSpace in
/-- Antisymmetric products of the scalar, x and z channels of two radial Dirac
matrices. The moments and complex parameters are independent on the two sides.
The scalar-x minor uses the advanced scalar first, as in the crossed Hall trace. -/
theorem radialDiracGreenMatrix_minors (v hbar : ℝ) (eR mR fR dfR eA mA fA dfA : ℂ) :
    let R := radialDiracGreenMatrix eR mR v hbar fR dfR
    let A := radialDiracGreenMatrix eA mA v hbar fA dfA
    let sR := pauliScalarCoefficient R
    let sA := pauliScalarCoefficient A
    let xR := pauliVectorCoefficient R .x
    let xA := pauliVectorCoefficient A .x
    let zR := pauliVectorCoefficient R .z
    let zA := pauliVectorCoefficient A .z
    (sR * zA - sA * zR =
      (eR * mA - eA * mR) * fR * fA) ∧
    (xR * zA - zR * xA =
      (-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        (mA * dfR * fA - mR * fR * dfA)) ∧
    (sA * xR - sR * xA =
      (-Complex.I * (((hbar * v : ℝ) : ℂ))) *
        (eA * fA * dfR - eR * fR * dfA)) := by
  dsimp only
  simp only [pauliScalarCoefficient_eq_entries, pauliVectorCoefficient_eq_entries]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [radialDiracGreenMatrix, pauliX, pauliZ] <;> ring

end

end QuantumTheory.Models.MassiveDirac
