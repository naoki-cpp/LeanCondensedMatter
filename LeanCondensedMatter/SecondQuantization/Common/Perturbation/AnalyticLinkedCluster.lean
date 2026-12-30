import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticLog
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries

set_option linter.style.header false

/-!
# Analytic finite-configuration linked-cluster bridge

For a finite configuration space, normalize the genuine interacting Dyson partition function by its
free constant term and take the principal complex logarithm near zero coupling. The generic analytic
logarithm theorem identifies its derivatives with the factorial-normalized coefficients of the
formal logarithm of the normalized Dyson trace series.

Particle-specific diagrammatic layers only need to identify those formal-log coefficients with their
connected contributions.

This module is statistics-independent but finite-configuration: the `[Fintype Config]` hypothesis
excludes the full bosonic occupation space even for finitely many bosonic modes. Bosonic analytic
linked-cluster results require a separate convergence-aware interacting Gibbs construction before
they can consume the generic analytic/formal logarithm theorem from `Analysis.PowerSeries`.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*} [Fintype Config] [Nonempty Config]

/-- The interacting analytic Dyson partition function normalized by its free constant term. -/
noncomputable def normalizedAnalyticDysonPartitionFunction (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) : ℂ :=
  have _hZ := constantCoeff_dysonTraceSeries_ne_zero energy β V
  ((PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹ •
    analyticDysonPartitionFunction energy β V) lam

@[simp]
theorem normalizedAnalyticDysonPartitionFunction_zero
    (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    normalizedAnalyticDysonPartitionFunction energy β V 0 = 1 := by
  change (PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹ *
    analyticDysonPartitionFunction energy β V 0 = 1
  rw [analyticDysonPartitionFunction_zero, ← constantCoeff_dysonTraceSeries energy β V]
  exact inv_mul_cancel₀ (constantCoeff_dysonTraceSeries_ne_zero energy β V)

/-- The principal local analytic logarithm of the normalized interacting partition function. -/
noncomputable def analyticNormalizedLogPartitionFunction (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) : ℂ :=
  Complex.log (normalizedAnalyticDysonPartitionFunction energy β V lam)

/-- Derivatives of the normalized analytic log partition function agree with the
factorial-normalized coefficients of the normalized formal Dyson logarithm. -/
theorem iteratedDeriv_analyticNormalizedLogPartitionFunction_eq_factorial_mul_coeff
    (energy : Config → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) :
    iteratedDeriv n (analyticNormalizedLogPartitionFunction energy β V) 0 =
      (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf
            (PowerSeries.normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V))) := by
  have _hZ := constantCoeff_dysonTraceSeries_ne_zero energy β V
  unfold analyticNormalizedLogPartitionFunction
  have hseries := (hasFPowerSeriesAt_analyticDysonPartitionFunction energy hβ V).const_smul
    (c := (PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹)
  change HasFPowerSeriesAt (normalizedAnalyticDysonPartitionFunction energy β V) _ 0 at hseries
  have hTaylor : PowerSeries.taylorSeries (normalizedAnalyticDysonPartitionFunction energy β V) =
      PowerSeries.normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V) := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hseries]
    ext m
    rw [PowerSeries.coeff_mk]
    change (PowerSeries.constantCoeff (dysonTraceSeries energy β V))⁻¹ *
        (FormalMultilinearSeries.ofScalars ℂ (dysonTraceCoeff energy β V)).coeff m =
      PowerSeries.coeff m
        (PowerSeries.normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V))
    have hcoeff : PowerSeries.coeff m (dysonTraceSeries energy β V) =
        dysonTraceCoeff energy β V m := by
      rw [dysonTraceSeries, PowerSeries.coeff_mk]
    rw [FormalMultilinearSeries.coeff_ofScalars, PowerSeries.normalizeByConstantCoeff,
      PowerSeries.coeff_C_mul, hcoeff]
  rw [← PowerSeries.egfCoeff_taylorSeries, PowerSeries.taylorSeries_clog hseries.analyticAt
    (normalizedAnalyticDysonPartitionFunction_zero energy β V), hTaylor, PowerSeries.egfCoeff]

end
end Common
end SecondQuantization
