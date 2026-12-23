import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option linter.style.header false

/-!
# Linear maps of entrywise interval integrals
-/

open MeasureTheory

namespace LinearMap

/-- A linear functional of finitely many matrix entries over an `RCLike` field commutes with
entrywise interval integration for any measure on the real line. A pointwise formula for the
linear functional may be substituted directly under the integral. -/
theorem prefactor_entrywise_intervalIntegral {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Finite ι] [Finite κ] {μ : Measure ℝ}
    (L : (ι → κ → 𝕜) →ₗ[𝕜] 𝕜) (kernel : ℝ → ι → κ → 𝕜) (prefactor : 𝕜)
    (a b : ℝ) (hkernel : ∀ i j, IntervalIntegrable (fun p => kernel p i j) μ a b)
    (f : ℝ → 𝕜) (hpoint : ∀ p, L (kernel p) = f p) :
    L (fun i j => prefactor * ∫ p in a..b, kernel p i j ∂μ) =
      prefactor * ∫ p in a..b, f p ∂μ := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  have hI : IntervalIntegrable kernel μ a b :=
    ⟨Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).1,
      Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).2⟩
  have heq : (∫ p in a..b, kernel p ∂μ) = fun i j => ∫ p in a..b, kernel p i j ∂μ := by
    funext i j
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Pi.smul_apply]
    rw [eval_integral (f := kernel) hI.def'.eval i,
      eval_integral (f := fun p => kernel p i) (hI.def'.eval i).eval j]
  change L (prefactor • (fun i j => ∫ p in a..b, kernel p i j ∂μ)) = _
  rw [map_smul, ← heq]
  have h := (L.toContinuousLinearMap.intervalIntegral_comp_comm hI).symm
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [h, smul_eq_mul]
  simp_rw [hpoint]

end LinearMap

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
