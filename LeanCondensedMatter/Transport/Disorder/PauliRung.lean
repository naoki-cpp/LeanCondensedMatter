import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder

set_option linter.style.header false

/-!
# In-plane Pauli ladder rung

[Ado et al., Eq. (9)](https://arxiv.org/pdf/1504.03658#page=4) order the factors as
`Gᴬ σₓ Gᴿ`. For the ladder convention `Gᴿ Γ Gᴬ` the longitudinal coefficient is unchanged
and the transverse coefficient has the opposite sign. The full angular integral gives
`2π`, not a circle mean. The two factors can also be on the same spectral side.
-/

namespace QuantumTheory.Transport
noncomputable section
open InternalSpace MeasureTheory ContinuousLinearMap
open scoped Interval

/-- Full-angle coefficient vector of an in-plane polar Pauli rung. -/
def pauliRungAngularCoefficient (aR aA dR dA : ℂ) : InPlaneCoefficientVector :=
  fun i => ((2 * Real.pi : ℝ) : ℂ) * pauliSandwichInPlaneCoefficients aR aA dR dA i

/-- The full-angle retarded-advanced polar Pauli rung acts through the canonical in-plane ladder
action, preserving the complete coefficient vector until the operator boundary. -/
theorem integral_inPlanePauliRung
    (aR aA bR bA dR dA : ℂ) (coefficients : InPlaneCoefficientVector) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarPauliOperator aR bR dR θ *
        inPlanePauliOperator coefficients *
        polarPauliOperator aA bA dA θ) =
      inPlanePauliOperator
        (inPlaneLadderAction (pauliRungAngularCoefficient aR aA dR dA) coefficients) := by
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
      simp [H, polarPauliInPlaneHarmonics, pauliRungAngularCoefficient, pauliSandwichInPlaneCoefficients,
        inPlaneLadderAction_apply_x, inPlaneLadderAction_apply_y, smul_add, smul_smul]
      module

/-- Full-angle trace of a polar Pauli rung with a measured in-plane Pauli vertex. -/
theorem integral_trace_inPlanePauliRung
    (measured : Fin 2) (q aL aR bL bR dL dR : ℂ)
    (coefficients : InPlaneCoefficientVector) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          polarPauliOperator aL bL dL θ *
          inPlanePauliOperator coefficients *
          polarPauliOperator aR bR dR θ)) =
      2 * q *
        inPlaneLadderAction
          (pauliRungAngularCoefficient aL aR dL dR) coefficients measured := by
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
    rw [integral_inPlanePauliRung]
    exact (trace_inPlanePauliOperator measured q
      (inPlaneLadderAction (pauliRungAngularCoefficient aL aR dL dR) coefficients)).symm

end
end QuantumTheory.Transport
