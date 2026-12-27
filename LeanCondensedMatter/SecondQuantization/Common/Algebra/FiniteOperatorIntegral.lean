import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Coefficientwise interval integration with finite column supports

A finite set of rows for each column suffices on arbitrary configuration spaces.
On finite spaces the full integral uses all rows.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- Integrate the entries in the specified finite set of rows of each column.
Entries outside these sets are zero. -/
noncomputable def operatorIntervalIntegralOn (S : Config → Finset Config)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.lift (AlgebraicFock Config) ℂ Config fun n =>
    Finsupp.indicator (S n) fun m _ => ∫ τ in a..b, matrixCoeff (F τ) m n

theorem operatorIntervalIntegralOn_basisState (S : Config → Finset Config)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) (n : Config) :
    operatorIntervalIntegralOn S F a b (basisState n) =
      Finsupp.indicator (S n) fun m _ => ∫ τ in a..b, matrixCoeff (F τ) m n := by
  simp [operatorIntervalIntegralOn, basisState, Finsupp.lift_apply, Finsupp.sum_single_index]

/-- A uniform column support on the unoriented interval makes the integral exact at every entry. -/
theorem matrixCoeff_operatorIntervalIntegralOn {S : Config → Finset Config}
    {F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config} {a b : ℝ}
    (hS : ∀ t ∈ Set.uIcc a b, ∀ n, (F t (basisState n)).support ⊆ S n) (m n : Config) :
    matrixCoeff (operatorIntervalIntegralOn S F a b) m n = ∫ t in a..b, matrixCoeff (F t) m n := by
  unfold matrixCoeff
  rw [operatorIntervalIntegralOn_basisState]
  by_cases hm : m ∈ S n
  · simp only [Finsupp.indicator_of_mem hm, matrixCoeff]
  rw [Finsupp.indicator_of_notMem hm]
  calc
    (0 : ℂ) = ∫ _t in a..b, (0 : ℂ) := by simp
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact (Finsupp.notMem_support_iff.mp fun h => hm (hS t ht n h)).symm

variable [Fintype Config]

/-- On finite configuration spaces all rows can be integrated at once. -/
noncomputable def operatorIntervalIntegral
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  operatorIntervalIntegralOn (fun _ => Finset.univ) F a b

theorem matrixCoeff_operatorIntervalIntegral
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ) (m n : Config) :
    matrixCoeff (operatorIntervalIntegral F a b) m n = ∫ τ in a..b, matrixCoeff (F τ) m n := by
  exact matrixCoeff_operatorIntervalIntegralOn (S := fun _ => Finset.univ) (F := F)
    (a := a) (b := b) (fun _ _ _ => Finset.subset_univ _) m n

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
