import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-!
# Frequency-domain retarded susceptibility

This module extracts the causal time-difference kernel

`χᴿ_AB(τ) = χᴿ_AB(τ, 0)`

from the two-time retarded susceptibility.  Under stationarity, the full two-time kernel is recovered
as `χᴿ_AB(t, s) = χᴿ_AB(t - s)`.

The frequency-domain convention is

`χᴿ_AB(ω) = ∫ τ : ℝ, exp (i ω τ) χᴿ_AB(τ)`.

Because the time-difference kernel vanishes for `τ < 0`, this is the one-sided transform usually
written as an integral over `[0, ∞)`. The transform is a totalized Bochner integral; results using
its analytic properties require integrability separately. No switching parameter, long-time limit,
or `η → 0` prescription is introduced in this module. Dynamics are supplied as a unitary group
with explicit `hbar`, without a bounded-generator hypothesis.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The causal one-time-difference kernel obtained by fixing the source time to zero. -/
noncomputable def retardedTimeDifferenceKernel
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (τ : ℝ) : ℂ :=
  retardedSusceptibility U hbar expectation A B τ 0

@[simp]
theorem retardedTimeDifferenceKernel_eq_zero_of_neg
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) {τ : ℝ} (hτ : τ < 0) :
    retardedTimeDifferenceKernel U hbar expectation A B τ = 0 := by
  simpa [retardedTimeDifferenceKernel] using
    (retardedSusceptibility_eq_zero_of_lt U hbar expectation A B hτ)

@[simp]
theorem retardedTimeDifferenceKernel_eq_commutatorSusceptibility_of_nonneg
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) {τ : ℝ} (hτ : 0 ≤ τ) :
    retardedTimeDifferenceKernel U hbar expectation A B τ =
      commutatorSusceptibility U hbar expectation A B τ 0 := by
  simp [retardedTimeDifferenceKernel, retardedSusceptibility, hτ]

/-- A stationary expectation makes the full retarded susceptibility a function only of `t - s`. -/
theorem retardedSusceptibility_eq_retardedTimeDifferenceKernel_of_stationary
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary U expectation)
    (A B : H →L[ℂ] H) (t s : ℝ) :
    retardedSusceptibility U hbar expectation A B t s =
      retardedTimeDifferenceKernel U hbar expectation A B (t - s) := by
  simpa [retardedTimeDifferenceKernel, retardedSusceptibility] using
    (retardedSusceptibility_eq_timeDifference_of_stationary
      U hbar expectation hstationary A B t s)

/-- Fourier phase convention `exp (i ω τ)`. -/
noncomputable def frequencyPhase (ω τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))

@[simp]
theorem frequencyPhase_zero_frequency (τ : ℝ) :
    frequencyPhase 0 τ = 1 := by
  simp [frequencyPhase]

@[simp]
theorem frequencyPhase_zero_time (ω : ℝ) :
    frequencyPhase ω 0 = 1 := by
  simp [frequencyPhase]

/-- The oscillatory integrand defining the frequency-domain retarded susceptibility. -/
noncomputable def frequencySusceptibilityIntegrand
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω τ : ℝ) : ℂ :=
  frequencyPhase ω τ * retardedTimeDifferenceKernel U hbar expectation A B τ

@[simp]
theorem frequencySusceptibilityIntegrand_eq_zero_of_neg
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω : ℝ) {τ : ℝ} (hτ : τ < 0) :
    frequencySusceptibilityIntegrand U hbar expectation A B ω τ = 0 := by
  simp [frequencySusceptibilityIntegrand,
    retardedTimeDifferenceKernel_eq_zero_of_neg U hbar expectation A B hτ]

@[simp]
theorem frequencySusceptibilityIntegrand_zero_frequency
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (τ : ℝ) :
    frequencySusceptibilityIntegrand U hbar expectation A B 0 τ =
      retardedTimeDifferenceKernel U hbar expectation A B τ := by
  simp [frequencySusceptibilityIntegrand]

/-- Frequency-domain retarded susceptibility with convention `exp (i ω τ)`.

The integral is totalized in the same sense as Mathlib's Bochner integral. Results that use its
analytic properties carry the required integrability hypotheses explicitly. -/
noncomputable def frequencyDomainSusceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω : ℝ) : ℂ :=
  ∫ τ : ℝ, frequencySusceptibilityIntegrand U hbar expectation A B ω τ

/-- At zero frequency, the transform is the integral of the causal time-difference kernel. -/
theorem frequencyDomainSusceptibility_zero_frequency
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) :
    frequencyDomainSusceptibility U hbar expectation A B 0 =
      ∫ τ : ℝ, retardedTimeDifferenceKernel U hbar expectation A B τ := by
  simp [frequencyDomainSusceptibility, frequencySusceptibilityIntegrand]

end
end LinearResponse
end QuantumTheory
