import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Coefficientwise interval integration on a finite configuration space

For finite `Config`, integrate each complex matrix coefficient of an endomorphism of
`AlgebraicFock Config`. This construction uses neither an operator norm nor an evolution
law. The Gibbs expectation and continuous-operator realizations are separate consumers.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*} [Fintype Config]

/-- The coefficientwise interval integral sends each `basisState n` to the vector of
integrated matrix coefficients in column `n`. -/
noncomputable def operatorIntervalIntegral
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.lift (AlgebraicFock Config) ℂ Config fun n =>
    Finsupp.equivFunOnFinite.symm fun m => ∫ τ in a..b, matrixCoeff (F τ) m n

/-- Matrix coefficients of the integral are the corresponding scalar interval integrals. -/
theorem matrixCoeff_operatorIntervalIntegral
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) (m n : Config) :
    matrixCoeff (operatorIntervalIntegral F a b) m n = ∫ τ in a..b, matrixCoeff (F τ) m n := by
  simp [matrixCoeff, operatorIntervalIntegral, basisState, Finsupp.lift_apply]

theorem operatorIntervalIntegral_add
    (F G : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b)
    (hG : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (G τ) m n) MeasureTheory.volume a b) :
    operatorIntervalIntegral (fun τ => F τ + G τ) a b =
      operatorIntervalIntegral F a b + operatorIntervalIntegral G a b := by
  refine matrixCoeff_ext fun m n => ?_
  simp only [← matrixCoeffLinear_apply, map_add]
  simp only [matrixCoeffLinear_apply, matrixCoeff_operatorIntervalIntegral]
  exact intervalIntegral.integral_add (hF m n) (hG m n)

theorem operatorIntervalIntegral_smul (c : ℂ)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) :
    operatorIntervalIntegral (fun τ => c • F τ) a b = c • operatorIntervalIntegral F a b := by
  refine matrixCoeff_ext fun m n => ?_
  simp only [← matrixCoeffLinear_apply, map_smul]
  simp only [matrixCoeffLinear_apply, smul_eq_mul, matrixCoeff_operatorIntervalIntegral]
  exact intervalIntegral.integral_const_mul _ _

/-- Left multiplication commutes with integration when all entries of the family are
interval-integrable. No commutation between the operators is assumed. -/
theorem comp_operatorIntervalIntegral (L : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ (k n : Config), IntervalIntegrable (fun σ => matrixCoeff (F σ) k n)
      MeasureTheory.volume a b) :
    L * operatorIntervalIntegral F a b = operatorIntervalIntegral (fun σ => L * F σ) a b := by
  refine matrixCoeff_ext fun m n => ?_
  simp only [matrixCoeff_comp, matrixCoeff_operatorIntervalIntegral]
  rw [intervalIntegral.integral_finsetSum fun k _ => (hF k n).const_mul (matrixCoeff L m k)]
  simp only [intervalIntegral.integral_const_mul]

end Common
end SecondQuantization
