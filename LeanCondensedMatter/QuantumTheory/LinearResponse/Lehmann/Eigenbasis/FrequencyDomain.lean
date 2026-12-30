import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.TimeDomain
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Integrability

set_option linter.style.header false

/-!
# Frequency-domain eigenbasis Lehmann representation

This module completes the fixed-positive-rate eigenbasis bridge.  On the causal half-line, the
switched susceptibility integrand is the countable sum of damped modes obtained from the same
`LehmannTransitionData` records as the time-domain series.  Absolute transition-weight summability
and the common exponential envelope justify exchanging that countable sum with the Bochner time
integral.

For `η > 0`, the resulting identity is

`χᴿ_AB(ω,η) = ∑' (m,n), Wₘₙ / (η - i(ω + (Eₘ-Eₙ)/ℏ))`,

where `Wₘₙ = (i/ℏ)(pₘ-pₙ)AₘₙBₙₘ`.  The finite-dimensional theorem is an immediate finite-sum
corollary.  No `η → 0⁺`, `ω → 0`, or long-time limit is formed here.
-/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}
variable (system : BoundedFreeSystem H)

/-- The eigenbasis Lehmann series converges at every positive switching rate. -/
theorem summable_eigenbasisLehmannSeries_of_pos
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) (heta : 0 < eta) :
    Summable fun mn : ι × ι =>
      (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta :=
  LehmannTransitionData.summable_frequencyTerm_of_pos omega eta
    (eigenbasisTransitionData system data A B)
    (summable_norm_eigenbasisTransitionWeight system data A B) heta

/-- The fixed-positive-rate physical susceptibility equals the countable eigenbasis Lehmann
resolvent series. -/
theorem adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
    [Countable ι]
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) (hη : 0 < eta) :
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) A B omega eta
        (adiabaticIntegrable_of_bounded_pos system _ _ _ _ _ hη).integrable =
      eigenbasisLehmannSeries system data A B omega eta
        (summable_eigenbasisLehmannSeries_of_pos system data A B omega eta hη) := by
  have hi := (adiabaticIntegrable_of_bounded_pos system
    (eigenbasisDensityOperator system data).expectation A B omega eta hη).integrable
  have hhalf := hi.integrableOn (s := Ioi (0 : ℝ))
  have hw := summable_norm_eigenbasisTransitionWeight system data A B
  have hseries := LehmannTransitionData.integrableOn_tsum_adiabaticTimeTerm_Ioi_zero
    (eigenbasisTransitionData system data A B) omega eta hη hw
  have hs (t : ℝ) := LehmannTransitionData.summable_adiabaticTimeTerm
    (eigenbasisTransitionData system data A B) omega eta t hw
  rw [adiabaticFrequencyDomainSusceptibility,
    integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero
      (freePropagatorGroup system) system.hbar
      ((eigenbasisDensityOperator system data).expectation) A B omega eta hi]
  rw [eigenbasisLehmannSeries,
    ← LehmannTransitionData.integral_tsum_adiabaticTimeTerm_Ioi_zero
      (eigenbasisTransitionData system data A B) omega eta hη
      (summable_norm_eigenbasisTransitionWeight system data A B)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro τ hτ
  have ht : Summable (eigenbasisTimeDomainTerm system data A B τ) := by
    apply Summable.of_norm
    simpa only [eigenbasisTimeDomainTerm, LehmannTransitionData.norm_timeTerm] using hw
  have hswitched := ht.mul_left (Complex.exp ((Complex.I * (omega : ℂ) - (eta : ℂ)) * (τ : ℂ)))
  rw [adiabaticFrequencySusceptibilityIntegrand,
    retardedSusceptibility_eigenbasis_eq_timeDomainSeries_of_le
      system data A B (le_of_lt hτ), sub_zero, eigenbasisTimeDomainSeries, ← tsum_mul_left]
  rfl

/-- In finite dimension, the physical susceptibility is the conventional finite double Lehmann
sum. -/
theorem adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_finite_sum
    [Fintype ι]
    (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (omega eta : ℝ) (hη : 0 < eta) :
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) A B omega eta
        (adiabaticIntegrable_of_bounded_pos system _ _ _ _ _ hη).integrable =
      ∑ mn : ι × ι,
        (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta := by
  rw [adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
    system data A B omega eta hη]
  exact eigenbasisLehmannSeries_eq_finite_sum system data A B omega eta

end
end LinearResponse
end QuantumTheory
