import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteOperatorIntegral
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Finite Gibbs coordinate formulas

The finite free trace and the Gibbs expectation use the same real partition function.
The expectation also commutes with coefficientwise operator integration.

These facts are thermal infrastructure independent of Bloch--de Dominicis. Pairing-specific modules
consume this API downstream; perturbative finite-coordinate calculations may use it directly.
-/

namespace SecondQuantization
namespace Common

open scoped Classical
open QuantumTheory

variable {Config : Type*}

/-- On finite configurations, the summability-aware trace reduces to the ordinary algebraic
trace. This is not a Hilbert-space trace-class assertion. -/
theorem tsumTrace_eq_traceFock [Finite Config]
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    Finsupp.tsumTrace A Summable.of_finite = LinearMap.trace ℂ (AlgebraicFock Config) A := by
  letI := Fintype.ofFinite Config
  unfold Finsupp.tsumTrace
  rw [tsum_fintype, Finsupp.trace_eq_sum_diagonal]

/-- The free trace is the real partition function `Z₀ = Tr exp(-βH₀)` cast to `ℂ`.
See Shnirman, *Statistical Physics (Part II)*, §II, after (12). -/
theorem traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction [Finite Config]
    (energy : Config → ℝ) (β : ℝ) :
    LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) =
      (eigenbasisPartitionFunction energy β : ℂ) := by
  letI := Fintype.ofFinite Config
  unfold eigenbasisPartitionFunction
  rw [Finsupp.trace_eq_sum_diagonal, tsum_fintype, Complex.ofReal_sum]
  change (∑ n : Config, matrixCoeff (diagonalEvolution energy (-β)) n n) = _
  simp only [matrixCoeff_diagonalEvolution_eq_ite, ite_true, eigenbasisBoltzmannWeight,
    Complex.ofReal_exp]

variable [Nonempty Config]

/-- The finite Gibbs partition trace is nonzero. -/
theorem traceFock_diagonalEvolution_ne_zero [Finite Config] (energy : Config → ℝ) (β : ℝ) :
    LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) ≠ 0 := by
  rw [traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
  exact_mod_cast (ne_of_gt
    (eigenbasisPartitionFunction_pos energy β (eigenbasisGibbsSummable_of_finite energy β)))

theorem finite_tsumTrace_diagonalEvolution_ne_zero [Finite Config] (energy : Config → ℝ) (β : ℝ) :
    Finsupp.tsumTrace (diagonalEvolution energy (-β)) Summable.of_finite ≠ 0 := by
  rw [tsumTrace_eq_traceFock]
  exact traceFock_diagonalEvolution_ne_zero energy β

variable [Fintype Config]

/-- The finite Gibbs expectation is the normalized physical trace
`Tr[e^{-βH₀}A] / Tr[e^{-βH₀}]`. -/
theorem finiteGibbsExpectation_eq_trace_div (energy : Config → ℝ) (β : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    finiteGibbsExpectation energy β A =
      LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β) * A) /
        LinearMap.trace ℂ (AlgebraicFock Config) (diagonalEvolution energy (-β)) := by
  have _hZ := traceFock_diagonalEvolution_ne_zero energy β
  have _hp : (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) ≠ 0 := by
    rw [← traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
    exact _hZ
  rw [finiteGibbsExpectation_eq_sum, Finsupp.trace_eq_sum_diagonal,
    traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
  change _ = (∑ n : Config, matrixCoeff (diagonalEvolution energy (-β) * A) n n) / _
  rw [div_eq_inv_mul, Finset.mul_sum]
  simp only [matrixCoeff_diagonalEvolution_comp,
    eigenbasisGibbsProbability_eq _ _ (eigenbasisGibbsSummable_of_finite energy β),
    eigenbasisBoltzmannWeight, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, mul_assoc]

/-- The finite density-state Gibbs expectation evaluates the common summable
diagonal-trace ratio, with its convergence domain automatic for finite configurations. -/
theorem finiteGibbsExpectation_eq_summableDiagonalTraceRatioLinear
    (energy : Config → ℝ) (β : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    finiteGibbsExpectation energy β A =
      Finsupp.summableDiagonalTraceRatioLinear (diagonalEvolution energy (-β)) Summable.of_finite
        (finite_tsumTrace_diagonalEvolution_ne_zero energy β)
        ⟨A, Summable.of_finite⟩ := by
  change finiteGibbsExpectation energy β A =
    Finsupp.tsumTrace (diagonalEvolution energy (-β) * A) Summable.of_finite /
      Finsupp.tsumTrace (diagonalEvolution energy (-β)) Summable.of_finite
  have _hZ := finite_tsumTrace_diagonalEvolution_ne_zero energy β
  have _ht := traceFock_diagonalEvolution_ne_zero energy β
  rw [tsumTrace_eq_traceFock, tsumTrace_eq_traceFock]
  exact finiteGibbsExpectation_eq_trace_div energy β A

/-- The finite Gibbs expectation commutes with coefficientwise operator integration. -/
theorem finiteGibbsExpectation_operatorIntervalIntegral
    (energy : Config → ℝ) (β : ℝ)
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (a b : ℝ)
    (hF : ∀ n : Config, IntervalIntegrable
      (fun τ => matrixCoeff (F τ) n n) MeasureTheory.volume a b) :
    have _hint : IntervalIntegrable (fun τ => finiteGibbsExpectation energy β (F τ))
        MeasureTheory.volume a b := by
      have heq : (fun τ => finiteGibbsExpectation energy β (F τ)) =
          ∑ n, fun τ => (eigenbasisGibbsProbability energy β n : ℂ) * matrixCoeff (F τ) n n := by
        funext τ
        simp only [Finset.sum_apply, finiteGibbsExpectation_eq_sum]
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ fun n _ =>
        (hF n).const_mul (eigenbasisGibbsProbability energy β n : ℂ)
    finiteGibbsExpectation energy β (operatorIntervalIntegral F a b) =
      ∫ τ in a..b, finiteGibbsExpectation energy β (F τ) := by
  intro hint
  have _hsum : IntervalIntegrable (fun τ => ∑ n, (eigenbasisGibbsProbability energy β n : ℂ) *
      matrixCoeff (F τ) n n) MeasureTheory.volume a b := by
    simpa only [finiteGibbsExpectation_eq_sum] using hint
  simp_rw [finiteGibbsExpectation_eq_sum, matrixCoeff_operatorIntervalIntegral,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun n _ =>
    (hF n).const_mul (eigenbasisGibbsProbability energy β n : ℂ)).symm

end Common
end SecondQuantization
