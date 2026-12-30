import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import Mathlib.RingTheory.PowerSeries.Basic

set_option linter.style.header false

/-!
# Finite-configuration Dyson trace series

For finite configurations, the Boltzmann-weighted diagonal sum of an algebraic Dyson coefficient
is its thermal trace. Normalizing by the free partition function gives the corresponding Gibbs
expectations. This formal series makes no convergence claim.
-/

namespace SecondQuantization
namespace Common

open PowerSeries

variable {Config : Type*}

/-- The finite Boltzmann-weighted diagonal sum of the `n`-th Dyson coefficient. -/
noncomputable def dysonTraceCoeff [Finite Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) : ℂ :=
  letI := Fintype.ofFinite Config
  ∑ c : Config, matrixCoeff (diagonalEvolution energy (-β) * dysonCoeff energy V n β) c c

/-- The finite sum is the ordinary trace `Tr[e^(−βH₀) Dₙ(β)]`. -/
theorem dysonTraceCoeff_eq_trace [Finite Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) :
    dysonTraceCoeff energy β V n = LinearMap.trace ℂ (AlgebraicFock Config)
      (diagonalEvolution energy (-β) * dysonCoeff energy V n β) := by
  letI := Fintype.ofFinite Config
  exact (Finsupp.trace_eq_sum_diagonal _).symm

/-- The formal power series whose coefficients are the finite Dyson trace coefficients. -/
noncomputable def dysonTraceSeries [Finite Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) : PowerSeries ℂ :=
  PowerSeries.mk (dysonTraceCoeff energy β V)

/-- The constant term of the Dyson trace series is the free partition function `Z₀`. -/
theorem constantCoeff_dysonTraceSeries [Finite Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    PowerSeries.constantCoeff (dysonTraceSeries energy β V) =
      (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, dysonTraceSeries, PowerSeries.coeff_mk,
    dysonTraceCoeff_eq_trace, dysonCoeff_zero, ← Module.End.one_eq_id, mul_one,
    traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]

variable [Nonempty Config]

/-- The finite Dyson trace series has nonzero constant coefficient. -/
theorem constantCoeff_dysonTraceSeries_ne_zero [Finite Config] (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    PowerSeries.constantCoeff (dysonTraceSeries energy β V) ≠ 0 := by
  rw [constantCoeff_dysonTraceSeries, ← traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
  exact traceFock_diagonalEvolution_ne_zero energy β

/-- On a nonempty finite configuration space, the free-normalized partition series has
constant term one. -/
theorem constantCoeff_normalizeByConstantCoeff_dysonTraceSeries [Finite Config]
    {energy : Config → ℝ} {β : ℝ} {V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config} :
    constantCoeff (normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V)) = 1 :=
  constantCoeff_normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V)

/-- The normalized Dyson partition series has invertible constant term. -/
theorem constantCoeff_normalizeByConstantCoeff_dysonTraceSeries_ne_zero [Finite Config]
    {energy : Config → ℝ} {β : ℝ} {V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config} :
    constantCoeff (normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V)) ≠ 0 :=
  constantCoeff_normalizeByConstantCoeff_dysonTraceSeries.trans_ne one_ne_zero

/-- Division by the normalized partition series is equivalent to the product factorization. -/
theorem mul_inv_normalizedDysonTraceSeries_eq_iff [Finite Config]
    {energy : Config → ℝ} {β : ℝ} {V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config}
    {D Y : PowerSeries ℂ} :
    D * (normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V))⁻¹ = Y ↔
      D = Y * normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V) := by
  let P := normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V)
  have hP : constantCoeff P ≠ 0 := constantCoeff_normalizeByConstantCoeff_dysonTraceSeries_ne_zero
  exact (eq_comm (a := D * P⁻¹)).trans ((eq_mul_inv_iff_mul_eq hP).trans eq_comm)

variable [Fintype Config]

/-- The normalized Dyson-series coefficient is the finite Gibbs expectation of the
bare Dyson coefficient, independently of particle statistics. -/
theorem coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation
    (energy : Config → ℝ) (β : ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.normalizeByConstantCoeff (constantCoeff_dysonTraceSeries_ne_zero energy β V)) =
      finiteGibbsExpectation energy β (dysonCoeff energy V n β) := by
  have _hcoeff := constantCoeff_dysonTraceSeries_ne_zero energy β V
  have _hZ := traceFock_diagonalEvolution_ne_zero energy β
  have _hp : (QuantumTheory.eigenbasisPartitionFunction energy β : ℂ) ≠ 0 := by
    rw [← traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction]
    exact _hZ
  rw [PowerSeries.normalizeByConstantCoeff, PowerSeries.coeff_C_mul,
    constantCoeff_dysonTraceSeries, dysonTraceSeries, PowerSeries.coeff_mk,
    dysonTraceCoeff_eq_trace, finiteGibbsExpectation_eq_trace_div,
    traceFock_diagonalEvolution_eq_eigenbasisPartitionFunction, div_eq_inv_mul]

end Common
end SecondQuantization
