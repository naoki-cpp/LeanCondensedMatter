import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-!
# Causal time-difference susceptibility kernel

This module extracts `χᴿ_AB(τ) = χᴿ_AB(τ, 0)` from the two-time retarded susceptibility.
Under stationarity, the full kernel is recovered as `χᴿ_AB(t, s) = χᴿ_AB(t - s)`.
The frequency-domain transform of this kernel is defined in `Frequency.AdiabaticSwitching`.
Dynamics are supplied as a unitary group with explicit `hbar`, without a bounded-generator hypothesis.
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

end
end LinearResponse
end QuantumTheory
