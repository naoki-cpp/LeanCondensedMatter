import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

open MeasureTheory ContinuousLinearMap
open scoped Interval

/-- Coefficients of the in-plane Pauli sandwich integrated over a full turn. -/
def integratedPauliSandwichCoefficients (aR aA dR dA : ℂ) : Fin 2 → ℂ :=
  fun i => ((2 * Real.pi : ℝ) : ℂ) * pauliSandwichInPlaneCoefficients aR aA dR dA i

/-- Integrating a polar Pauli sandwich acts on the in-plane coefficients by a planar block. -/
theorem integral_polarPauliOperator_inPlane_sandwich
    (aR aA bR bA dR dA : ℂ) (coefficients : Fin 2 → ℂ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarPauliOperator aR bR dR θ *
        inPlanePauliOperator coefficients *
        polarPauliOperator aA bA dA θ) =
      inPlanePauliOperator
        ((Matrix.planarRotationBlock (integratedPauliSandwichCoefficients aR aA dR dA)).mulVec coefficients) := by
  let H := polarPauliInPlaneHarmonics aR bR dR aA bA dA coefficients
  let L := (Matrix.toEuclideanCLM : PauliMatrix ≃⋆ₐ[ℂ] PauliOperator).toAlgEquiv.toLinearEquiv.toLinearMap
  calc
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (H.map L).eval θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      rw [H.eval_map]
      change _ = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (H.eval θ)
      simp only [polarPauliOperator, inPlanePauliOperator_eq_toEuclideanCLM, ← map_mul]
      rw [polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    _ = _ := by
      rw [(H.map L).integral_eval, inPlanePauliOperator_eq_toEuclideanCLM]
      change (((2 * Real.pi : ℝ) : ℂ) • L H.constant) = L _
      rw [← map_smul]
      apply congrArg L
      simp [H, polarPauliInPlaneHarmonics, integratedPauliSandwichCoefficients, pauliSandwichInPlaneCoefficients,
        Matrix.planarRotationBlock_mulVec_zero, Matrix.planarRotationBlock_mulVec_one, smul_add, smul_smul]
      module

/-- Trace projection of the full angular integral onto either in-plane Pauli axis. -/
theorem integral_trace_polarPauliOperator_inPlane_sandwich
    (measured : Fin 2) (q aL aR bL bR dL dR : ℂ)
    (coefficients : Fin 2 → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          polarPauliOperator aL bL dL θ *
          inPlanePauliOperator coefficients *
          polarPauliOperator aR bR dR θ)) =
      2 * q *
        ((Matrix.planarRotationBlock (integratedPauliSandwichCoefficients aL aR dL dR)).mulVec coefficients) measured := by
  let rung : ℝ → PauliOperator := fun θ =>
    polarPauliOperator aL bL dL θ *
      inPlanePauliOperator coefficients *
      polarPauliOperator aR bR dR θ
  have hrungIntegrable : IntervalIntegrable rung volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact ((continuous_polarPauliOperator aL bL dL).mul continuous_const).mul
      (continuous_polarPauliOperator aR bR dR)
  let L : PauliOperator →L[ℂ] ℂ :=
    finiteDimensionalOperatorTrace.comp
      (ContinuousLinearMap.mul ℂ PauliOperator (q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)))
  convert L.intervalIntegral_comp_comm hrungIntegrable using 1
  · simp only [L, rung, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
  · dsimp only [rung]
    rw [integral_polarPauliOperator_inPlane_sandwich]
    exact (trace_inPlanePauliOperator measured q
      (((Matrix.planarRotationBlock (integratedPauliSandwichCoefficients aL aR dL dR)).mulVec coefficients))).symm

end
end InternalSpace
