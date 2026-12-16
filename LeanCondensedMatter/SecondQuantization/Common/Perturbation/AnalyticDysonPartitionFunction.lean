import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExponential
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Operator.Mul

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

/-- The one-variable formal multilinear series of Common Dyson trace coefficients. -/
noncomputable def dysonTraceFPowerSeries (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (dysonTraceCoeff energy β V)

@[simp]
theorem coeff_dysonTraceFPowerSeries (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) :
    (dysonTraceFPowerSeries energy β V).coeff n = dysonTraceCoeff energy β V n := by
  simp [dysonTraceFPowerSeries]

/-- Taylor-series packaging at zero for downstream analytic logarithms. -/
theorem hasFPowerSeriesAt_analyticDysonPartitionFunction
    (energy : Config → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    HasFPowerSeriesAt (analyticDysonPartitionFunction energy β V)
      (dysonTraceFPowerSeries energy β V) 0 := by
  refine ⟨⊤, ?_, by simp, ?_⟩
  · apply ge_of_eq
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa [dysonTraceFPowerSeries, norm_mul, norm_pow, mul_comm] using
      (hasSum_dysonTraceCoeff_analyticDysonPartitionFunction energy hβ V (r : ℂ)).summable.norm
  · intro lam _
    simpa [dysonTraceFPowerSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hasSum_dysonTraceCoeff_analyticDysonPartitionFunction energy hβ V lam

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
