import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExponential
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Analytic finite-configuration Dyson partition function

For a finite configuration type, a diagonal unperturbed Hamiltonian, and an arbitrary interaction,
the interacting partition function is the finite-dimensional trace
`Tr exp(-β (H₀ + λV))`. Its Taylor coefficients are the statistics-independent
`dysonTraceCoeff` values.

Particle-specific perturbation theories should specialize this Common construction rather than
rebuild the analytic partition-function layer.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*} [Fintype Config]

/-- The finite-dimensional interacting partition function `Tr exp(-β (H₀ + λV))`. -/
noncomputable def analyticDysonPartitionFunction (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam))

/-- Multiplying a finite Gibbs expectation by the free partition function recovers
the unnormalized insertion trace in the continuous operator algebra. -/
theorem eigenbasisPartitionFunction_mul_finiteGibbsExpectation [Nonempty Config]
    (energy : Config → ℝ) (β : ℝ) (A : Module.End ℂ (AlgebraicFock Config)) :
    (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) * finiteGibbsExpectation energy β A =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (continuousDiagonalEvolution energy (-β) * finiteContinuousOperatorAlgEquiv A) := by
  rw [finiteGibbsExpectation_eq_trace_div,
    ← traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction, mul_comm,
    div_mul_cancel₀ _ (traceFock_diagonalEvolution_ne_zero energy β),
    continuousDiagonalEvolution, ← map_mul, finiteDimensionalOperatorTrace_finiteContinuousOperator]

/-! ## Partition-function series and analyticity -/

/-- The Common Dyson trace coefficients sum to the interacting partition function. -/
theorem hasSum_dysonTraceCoeff_analyticDysonPartitionFunction
    (energy : Config → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) :
    HasSum
      (fun n : ℕ => lam ^ n * dysonTraceCoeff energy β V n)
      (analyticDysonPartitionFunction energy β V lam) := by
  let trace : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    ContinuousLinearMap.finiteDimensionalOperatorTrace
  refine ((hasSum_dysonPropagatorCoeff energy V hβ lam).map trace trace.continuous).congr_fun ?_
  intro n
  rw [Function.comp_apply, map_smul, smul_eq_mul, dysonPropagatorCoeff,
    continuousDiagonalEvolution, ← map_mul]
  rw [dysonTraceCoeff_eq_trace, ← finiteDimensionalOperatorTrace_finiteContinuousOperator]

/-- Taylor-series packaging at zero for downstream analytic logarithms. -/
theorem hasFPowerSeriesAt_analyticDysonPartitionFunction
    (energy : Config → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    HasFPowerSeriesAt (analyticDysonPartitionFunction energy β V)
      (.ofScalars ℂ (dysonTraceCoeff energy β V)) 0 :=
  (HasFPowerSeriesOnBall.of_hasSum_pow_mul
    (hasSum_dysonTraceCoeff_analyticDysonPartitionFunction energy hβ V)).hasFPowerSeriesAt

/-- At zero coupling, the analytic partition function is the free partition function `Z₀`
for any real inverse temperature. -/
@[simp]
theorem analyticDysonPartitionFunction_zero
    (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    analyticDysonPartitionFunction energy β V 0 =
      (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) := by
  unfold analyticDysonPartitionFunction continuousInteractingHamiltonian
  simp only [zero_smul, add_zero]
  rw [← continuousDiagonalEvolution_eq_exp energy (-β), continuousDiagonalEvolution,
    finiteDimensionalOperatorTrace_finiteContinuousOperator,
    traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]

end
end Common
end SecondQuantization
