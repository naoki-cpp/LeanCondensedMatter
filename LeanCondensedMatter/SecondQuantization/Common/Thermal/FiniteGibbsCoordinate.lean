import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteTrace
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.FiniteOperatorIntegral
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Finite Gibbs coordinate formulas

This module owns the finite-coordinate realization of the canonical pure-point Gibbs expectation:
complex Boltzmann weights, diagonal-evolution trace formulas, the physical trace-ratio identity,
and compatibility with coefficientwise operator integration.

These facts are thermal infrastructure independent of Bloch--de Dominicis. Pairing-specific modules
consume this API downstream; perturbative finite-coordinate calculations may use it directly.
-/

namespace SecondQuantization
namespace Common

open scoped Classical
open QuantumTheory

variable {Config : Type*} [Fintype Config]

/-- The complex Boltzmann weight `e^{-βE(n)}` appearing in algebraic trace formulas. -/
noncomputable def boltzmannWeight (energy : Config → ℝ) (β : ℝ) (n : Config) : ℂ :=
  Complex.exp (((-β) * energy n : ℝ) : ℂ)

omit [Fintype Config] in
private theorem eigenbasisBoltzmannWeight_cast_eq_boltzmannWeight
    (energy : Config → ℝ) (β : ℝ) (n : Config) :
    ((eigenbasisBoltzmannWeight energy β n : ℝ) : ℂ) = boltzmannWeight energy β n := by
  rw [eigenbasisBoltzmannWeight, boltzmannWeight, Complex.ofReal_exp]

/-- The trace of the free diagonal evolution is the complex Boltzmann weight sum. -/
theorem traceFock_diagonalEvolution_eq_weightSum (energy : Config → ℝ) (β : ℝ) :
    LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) = ∑ n : Config, boltzmannWeight energy β n := by
  rw [traceFock_eq_sum_matrixCoeff]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [matrixCoeff_diagonalEvolution_eq_ite]
  simp [boltzmannWeight]

/-- On a finite configuration type, the canonical real pure-point partition function agrees,
after coercion to `ℂ`, with the finite complex Boltzmann-coordinate sum. -/
theorem coe_eigenbasisPartitionFunction_eq_sum_boltzmannWeight
    (energy : Config → ℝ) (β : ℝ) :
    ((eigenbasisPartitionFunction energy β : ℝ) : ℂ) =
      ∑ n : Config, boltzmannWeight energy β n := by
  rw [eigenbasisPartitionFunction, tsum_fintype]
  push_cast
  exact Finset.sum_congr rfl fun n _ =>
    eigenbasisBoltzmannWeight_cast_eq_boltzmannWeight energy β n

variable [Nonempty Config]

omit [Fintype Config] in
/-- The finite Gibbs partition trace is nonzero. -/
theorem traceFock_diagonalEvolution_ne_zero [Finite Config] (energy : Config → ℝ) (β : ℝ) :
    LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) ≠ 0 := by
  letI := Fintype.ofFinite Config
  rw [traceFock_diagonalEvolution_eq_weightSum,
    ← coe_eigenbasisPartitionFunction_eq_sum_boltzmannWeight]
  exact_mod_cast (ne_of_gt
    (eigenbasisPartitionFunction_pos energy β (eigenbasisGibbsSummable_of_finite energy β)))

/-- The canonical finite Gibbs expectation is the normalized physical trace
`Tr[e^{-βH₀}A] / Tr[e^{-βH₀}]`. -/
theorem finiteGibbsExpectation_eq_trace_div (energy : Config → ℝ) (β : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    finiteGibbsExpectation energy β A =
      LinearMap.trace ℂ (AlgebraicFock Config) ((diagonalEvolution energy (-β)).comp A) /
        LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) := by
  rw [finiteGibbsExpectation_eq_sum, traceFock_eq_sum_matrixCoeff,
    traceFock_diagonalEvolution_eq_weightSum]
  simp_rw [← Module.End.mul_eq_comp, matrixCoeff_diagonalEvolution_comp]
  change
    (∑ n : Config, (eigenbasisGibbsProbability energy β n : ℂ) * matrixCoeff A n n) =
      (∑ n : Config, boltzmannWeight energy β n * matrixCoeff A n n) /
        ∑ n : Config, boltzmannWeight energy β n
  simp_rw [eigenbasisGibbsProbability]
  have hZcast : ((eigenbasisPartitionFunction energy β : ℝ) : ℂ) =
      ∑ n : Config, boltzmannWeight energy β n :=
    coe_eigenbasisPartitionFunction_eq_sum_boltzmannWeight energy β
  have hZne : ((eigenbasisPartitionFunction energy β : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt
      (eigenbasisPartitionFunction_pos energy β (eigenbasisGibbsSummable_of_finite energy β)))
  rw [← hZcast]
  field_simp
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← eigenbasisBoltzmannWeight_cast_eq_boltzmannWeight energy β n]
  push_cast
  field_simp

/-- The finite density-state Gibbs expectation evaluates the common summable
diagonal-trace ratio, with its convergence domain automatic for finite configurations. -/
theorem finiteGibbsExpectation_eq_summableDiagonalTraceRatioLinear
    (energy : Config → ℝ) (β : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    finiteGibbsExpectation energy β A =
      Finsupp.summableDiagonalTraceRatioLinear (diagonalEvolution energy (-β))
        ⟨A, Summable.of_finite⟩ := by
  change finiteGibbsExpectation energy β A =
    Finsupp.tsumTrace ((diagonalEvolution energy (-β)).comp A) /
      Finsupp.tsumTrace (diagonalEvolution energy (-β))
  rw [tsumTrace_eq_traceFock, tsumTrace_eq_traceFock]
  exact finiteGibbsExpectation_eq_trace_div energy β A

/-- The canonical finite Gibbs expectation commutes with coefficientwise finite operator
integration. -/
theorem finiteGibbsExpectation_operatorIntervalIntegral
    (energy : Config → ℝ) (β : ℝ)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ n : Config, IntervalIntegrable
      (fun τ => matrixCoeff (F τ) n n) MeasureTheory.volume a b) :
    finiteGibbsExpectation energy β (operatorIntervalIntegral F a b) =
      ∫ τ in a..b, finiteGibbsExpectation energy β (F τ) := by
  simp_rw [finiteGibbsExpectation_eq_sum, matrixCoeff_operatorIntervalIntegral,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun n _ =>
    (hF n).const_mul (eigenbasisGibbsProbability energy β n : ℂ)).symm

end Common
end SecondQuantization
