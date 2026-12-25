import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation

set_option linter.style.header false

/-!
# Angular harmonics of a polar Pauli sandwich

No propagator relations are required between the two factors.
-/

namespace InternalSpace
noncomputable section
open AngularHarmonics

/-- In-plane Pauli sandwich coefficients before the full-angle factor `2π`.
When the inputs are propagator numerators, these are the corresponding rung numerators. -/
def pauliSandwichInPlaneCoefficients (aR aA dR dA : ℂ) : Fin 2 → ℂ :=
  ![aR * aA - dR * dA, Complex.I * (aA * dR - aR * dA)]

/-- Constant, first, and second angular harmonics of
`polarPauliMatrix aL bL dL θ * Γ * polarPauliMatrix aR bR dR θ` for an arbitrary in-plane `Γ`. -/
def polarPauliInPlaneHarmonics
    (aL bL dL aR bR dR : ℂ) (coefficients : Fin 2 → ℂ) :
    AngularHarmonicCoefficients PauliMatrix :=
  let c := pauliSandwichInPlaneCoefficients aL aR dL dR
  let scalar := aR * bL + aL * bR
  let scalarMix := bR * dL - bL * dR
  let mass := bR * dL + bL * dR
  let massMix := aL * bR - aR * bL
  {
    constant :=
      (c 0 * coefficients 0 - c 1 * coefficients 1) • pauliX +
        (c 1 * coefficients 0 + c 0 * coefficients 1) • pauliY
    firstCosine :=
      (scalar * coefficients 0 - Complex.I * scalarMix * coefficients 1) • (1 : PauliMatrix) +
        (mass * coefficients 0 - Complex.I * massMix * coefficients 1) • pauliZ
    firstSine :=
      (Complex.I * scalarMix * coefficients 0 + scalar * coefficients 1) • (1 : PauliMatrix) +
        (Complex.I * massMix * coefficients 0 + mass * coefficients 1) • pauliZ
    secondCosine :=
      (bL * bR * coefficients 0) • pauliX -
        (bL * bR * coefficients 1) • pauliY
    secondMixed :=
      (2 * bL * bR * coefficients 1) • pauliX +
        (2 * bL * bR * coefficients 0) • pauliY
  }

/-- Pointwise decomposition of a polar-Pauli sandwich into the canonical constant, first, and second
angular-harmonic evaluation used by ordinary and Fourier-weighted reduction. -/
theorem polarPauliMatrix_inPlane_sandwich_eq_harmonics
    (aL bL dL aR bR dR : ℂ) (coefficients : Fin 2 → ℂ) (θ : ℝ) :
    polarPauliMatrix aL bL dL θ *
        (coefficients 0 • pauliX + coefficients 1 • pauliY) *
        polarPauliMatrix aR bR dR θ =
      (polarPauliInPlaneHarmonics aL bL dL aR bR dR coefficients).eval θ := by
  let u := fun (b d : ℂ) i => pauliAxisComponent i (Real.cos θ * b) (Real.sin θ * b) d
  let vertex := fun i => pauliAxisComponent i (coefficients 0) (coefficients 1) 0
  have hp (a b d : ℂ) :
      polarPauliMatrix a b d θ = a • (1 : PauliMatrix) + pauliCombination (u b d) := by
    simp [polarPauliMatrix, u, pauliAxisComponent, pauliCombination_eq_components]
    module
  have hVertex : coefficients 0 • pauliX + coefficients 1 • pauliY =
      (0 : ℂ) • (1 : PauliMatrix) + pauliCombination vertex := by
    simp [vertex, pauliAxisComponent, pauliCombination_eq_components]
  rw [hp, hVertex, hp, pauliAffine_mul_pauliAffine, pauliAffine_mul_pauliAffine]
  simp [u, vertex, pauliCross, cross_apply,
    pauliAxisComponent, dotProduct_pauliAxis,
    pauliCombination_eq_components, polarPauliInPlaneHarmonics,
    pauliSandwichInPlaneCoefficients, AngularHarmonicCoefficients.eval]
  ring_nf
  simp [Complex.I_sq]
  module

end
end InternalSpace
