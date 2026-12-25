import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-! # Interval integration of planar rotation blocks -/

open MeasureTheory

namespace Matrix

/-- Integrating a planar block applied to a fixed vector commutes with entrywise integration. -/
theorem planarRotationBlock_mulVec_intervalIntegrable_and_integral_eq
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ}
    (rung : ℝ → (Fin 2 → 𝕜)) (coefficients : Fin 2 → 𝕜)
    (a b : ℝ) (hrung : ∀ i, IntervalIntegrable (fun p => rung p i) μ a b)
    (direction : Fin 2) :
    IntervalIntegrable (fun p => ((Matrix.planarRotationBlock (rung p)).mulVec coefficients) direction)
      μ a b ∧
    (∫ p in a..b, ((Matrix.planarRotationBlock (rung p)).mulVec coefficients) direction ∂μ) =
      ((Matrix.planarRotationBlock (fun i => ∫ p in a..b, rung p i ∂μ)).mulVec coefficients) direction := by
  fin_cases direction <;> simp only [Fin.zero_eta, Fin.mk_one,
    Matrix.planarRotationBlock_mulVec_zero, Matrix.planarRotationBlock_mulVec_one]
  · exact ⟨((hrung 0).mul_const _).sub ((hrung 1).mul_const _), by
      rw [intervalIntegral.integral_sub ((hrung 0).mul_const _) ((hrung 1).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]⟩
  · exact ⟨((hrung 1).mul_const _).add ((hrung 0).mul_const _), by
      rw [intervalIntegral.integral_add ((hrung 1).mul_const _) ((hrung 0).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]⟩

end Matrix
