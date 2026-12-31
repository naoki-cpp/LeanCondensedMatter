import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Full-angle integrals of polar Pauli operators

No propagator relations are required between the two factors.
-/

namespace InternalSpace
noncomputable section
open AngularHarmonics
open MeasureTheory ContinuousLinearMap
open scoped Interval

/-- Coefficients of the in-plane Pauli sandwich integrated over a full turn. -/
def integratedPauliSandwichCoefficients (aR aA dR dA : ℂ) : Fin 2 → ℂ :=
  fun i => ((2 * Real.pi : ℝ) : ℂ) * pauliSandwichInPlaneCoefficients aR aA dR dA i

/-- Interchanging the two propagators preserves the longitudinal coefficient
and reverses the transverse coefficient, even without a conjugacy assumption. -/
theorem pauliSandwichInPlane_swap (z w M N : ℂ) :
    Matrix.planarRotationBlock (pauliSandwichInPlaneCoefficients w z N M) =
      (Matrix.planarRotationBlock (pauliSandwichInPlaneCoefficients z w M N)).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.planarRotationBlock, pauliSandwichInPlaneCoefficients] <;> ring

/-- For conjugate spectral data the two current coefficients are real.
The oriented yx component measures the relative phase of energy and mass. -/
theorem pauliSandwichInPlane_conj (z M : ℂ) :
    pauliSandwichInPlaneCoefficients z (star z) M (star M) =
      ![((Complex.normSq z - Complex.normSq M : ℝ) : ℂ),
        ((2 * (z * star M).im : ℝ) : ℂ)] := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [pauliSandwichInPlaneCoefficients, Complex.star_def, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- Scalar propagator factors multiply both channels of the full angular response equally. -/
theorem integratedPauliSandwich_scaled (i j : Fin 2) (r a z w M N : ℂ) :
    Matrix.planarRotationBlock
        (integratedPauliSandwichCoefficients (r * z) (a * w) (r * M) (a * N)) i j =
      ((2 * Real.pi : ℝ) : ℂ) * (r * a) *
        Matrix.planarRotationBlock (pauliSandwichInPlaneCoefficients z w M N) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.planarRotationBlock, integratedPauliSandwichCoefficients,
      pauliSandwichInPlaneCoefficients] <;> ring

/-- Integrating a polar Pauli sandwich acts on the in-plane coefficients by a planar block. -/
theorem integral_polarPauliOperator_inPlane_sandwich
    (aR aA bR bA dR dA : ℂ) (coefficients : Fin 2 → ℂ) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarPauliOperator aR bR dR θ *
        inPlanePauliOperator coefficients *
        polarPauliOperator aA bA dA θ) =
      inPlanePauliOperator
        ((Matrix.planarRotationBlock (integratedPauliSandwichCoefficients aR aA dR dA)).mulVec coefficients) := by
  have _hint : IntervalIntegrable (fun θ => polarPauliOperator aR bR dR θ *
      inPlanePauliOperator coefficients * polarPauliOperator aA bA dA θ) volume 0 (2 * Real.pi) :=
    (((continuous_polarPauliOperator aR bR dR).mul continuous_const).mul
      (continuous_polarPauliOperator aA bA dA)).intervalIntegrable _ _
  let H := polarPauliInPlaneHarmonics aR bR dR aA bA dA coefficients
  let L := (Matrix.toEuclideanCLM : PauliMatrix ≃⋆ₐ[ℂ] PauliOperator).toAlgEquiv.toLinearEquiv.toLinearMap
  calc
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (H.mapRange L (map_zero L)).fourierSum AngularHarmonics.quadraticModes θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      rw [Finsupp.fourierSum_mapRange]
      change _ = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (H.fourierSum AngularHarmonics.quadraticModes θ)
      simp only [polarPauliOperator, inPlanePauliOperator_eq_toEuclideanCLM, ← map_mul]
      rw [polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    _ = _ := by
      rw [(H.mapRange L (map_zero L)).integral_fourierSum AngularHarmonics.zero_mem_quadraticModes, inPlanePauliOperator_eq_toEuclideanCLM]
      change (((2 * Real.pi : ℝ) : ℂ) • L (H 0)) = L _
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
  have _hL : IntervalIntegrable (fun θ => L (rung θ)) volume 0 (2 * Real.pi) :=
    ⟨L.integrable_comp hrungIntegrable.1, L.integrable_comp hrungIntegrable.2⟩
  have _htrace : IntervalIntegrable (fun θ => finiteDimensionalOperatorTrace
      ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
        polarPauliOperator aL bL dL θ * inPlanePauliOperator coefficients *
        polarPauliOperator aR bR dR θ)) volume 0 (2 * Real.pi) := by
    simpa only [L, rung, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
      using _hL
  convert L.intervalIntegral_comp_comm hrungIntegrable using 1
  · apply intervalIntegral.integral_congr
    intro θ _
    simp only [L, rung, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
  · dsimp only [rung]
    rw [integral_polarPauliOperator_inPlane_sandwich]
    exact (trace_inPlanePauliOperator measured q
      (((Matrix.planarRotationBlock (integratedPauliSandwichCoefficients aL aR dL dR)).mulVec coefficients))).symm

end
end InternalSpace
