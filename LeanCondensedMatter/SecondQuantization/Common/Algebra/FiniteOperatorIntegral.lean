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
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (_hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.lift (AlgebraicFock Config) ℂ Config fun n =>
    Finsupp.indicator (S n) fun m _ => ∫ τ in a..b, matrixCoeff (F τ) m n

theorem operatorIntervalIntegralOn_basisState (S : Config → Finset Config)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b) (n : Config) :
    operatorIntervalIntegralOn S F a b hF (basisState n) =
      Finsupp.indicator (S n) fun m _ => ∫ τ in a..b, matrixCoeff (F τ) m n := by
  simp [operatorIntervalIntegralOn, basisState, Finsupp.lift_apply, Finsupp.sum_single_index]

/-- A uniform column support on the unoriented interval makes the integral exact at every entry. -/
theorem matrixCoeff_operatorIntervalIntegralOn {S : Config → Finset Config}
    {F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config} {a b : ℝ}
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b)
    (hS : ∀ t ∈ Set.uIcc a b, ∀ n, (F t (basisState n)).support ⊆ S n) (m n : Config) :
    matrixCoeff (operatorIntervalIntegralOn S F a b hF) m n = ∫ t in a..b, matrixCoeff (F t) m n := by
  have _hmn : IntervalIntegrable (fun t => F t (basisState n) m) MeasureTheory.volume a b := hF m n
  unfold matrixCoeff
  rw [operatorIntervalIntegralOn_basisState]
  by_cases hm : m ∈ S n
  · simp only [Finsupp.indicator_of_mem hm, matrixCoeff]
  rw [Finsupp.indicator_of_notMem hm]
  have hzero : Set.EqOn (fun t => F t (basisState n) m) (fun _ => (0 : ℂ)) (Set.uIcc a b) :=
    fun t ht => Finsupp.notMem_support_iff.mp fun h => hm (hS t ht n h)
  simpa using (intervalIntegral.integral_congr (μ := MeasureTheory.volume) hzero).symm

variable [Fintype Config]

/-- On finite configuration spaces all rows can be integrated at once. -/
noncomputable abbrev operatorIntervalIntegral :=
  operatorIntervalIntegralOn (fun _ : Config => Finset.univ)

theorem matrixCoeff_operatorIntervalIntegral
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b) (m n : Config) :
    matrixCoeff (operatorIntervalIntegral F a b hF) m n = ∫ τ in a..b, matrixCoeff (F τ) m n := by
  apply matrixCoeff_operatorIntervalIntegralOn
  exact fun _ _ _ => Finset.subset_univ _

theorem operatorIntervalIntegral_add
    (F G : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b)
    (hG : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (G τ) m n) MeasureTheory.volume a b) :
    have hsum : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ + G τ) m n)
        MeasureTheory.volume a b := by
      intro m n
      simpa only [← matrixCoeffLinear_apply, map_add] using (hF m n).add (hG m n)
    operatorIntervalIntegral (fun τ => F τ + G τ) a b hsum =
      operatorIntervalIntegral F a b hF + operatorIntervalIntegral G a b hG := by
  intro hsum
  refine matrixCoeff_ext fun m n => ?_
  rw [matrixCoeff_operatorIntervalIntegral]
  exact (intervalIntegral.integral_add (hF m n) (hG m n)).trans
    (congrArg₂ (· + ·) (matrixCoeff_operatorIntervalIntegral F a b hF m n)
      (matrixCoeff_operatorIntervalIntegral G a b hG m n)).symm

theorem operatorIntervalIntegral_smul (c : ℂ)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (F τ) m n) MeasureTheory.volume a b) :
    have hmul : ∀ m n, IntervalIntegrable (fun τ => matrixCoeff (c • F τ) m n)
        MeasureTheory.volume a b := by
      intro m n
      simpa only [← matrixCoeffLinear_apply, map_smul, smul_eq_mul] using (hF m n).const_mul c
    operatorIntervalIntegral (fun τ => c • F τ) a b hmul = c • operatorIntervalIntegral F a b hF := by
  intro hmul
  refine matrixCoeff_ext fun m n => ?_
  rw [matrixCoeff_operatorIntervalIntegral]
  exact (intervalIntegral.integral_const_mul c (fun t => matrixCoeff (F t) m n)).trans
    (congrArg (c * ·) (matrixCoeff_operatorIntervalIntegral F a b hF m n)).symm

/-- Left multiplication commutes with integration when all entries of the family are
interval-integrable. No commutation between the operators is assumed. -/
theorem comp_operatorIntervalIntegral (L : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ (k n : Config), IntervalIntegrable (fun σ => matrixCoeff (F σ) k n)
      MeasureTheory.volume a b) :
    have hcomp : ∀ m n, IntervalIntegrable (fun σ => matrixCoeff (L * F σ) m n)
        MeasureTheory.volume a b := by
      intro m n
      rw [show (fun σ => matrixCoeff (L * F σ) m n) =
          ∑ k, fun σ => matrixCoeff L m k * matrixCoeff (F σ) k n from by
        funext σ
        simp only [matrixCoeff_comp, Finset.sum_apply]]
      exact IntervalIntegrable.sum Finset.univ fun k _ => (hF k n).const_mul (matrixCoeff L m k)
    L * operatorIntervalIntegral F a b hF = operatorIntervalIntegral (fun σ => L * F σ) a b hcomp := by
  intro hcomp
  refine matrixCoeff_ext fun m n => ?_
  have _hint := hcomp m n
  rw [matrixCoeff_operatorIntervalIntegral (fun σ => L * F σ)]
  simp only [matrixCoeff_comp, matrixCoeff_operatorIntervalIntegral]
  rw [intervalIntegral.integral_finsetSum fun k _ => (hF k n).const_mul (matrixCoeff L m k)]
  simp only [intervalIntegral.integral_const_mul]

end Common
end SecondQuantization
