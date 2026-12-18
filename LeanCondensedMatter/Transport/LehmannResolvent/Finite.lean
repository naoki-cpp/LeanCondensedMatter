import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.Transport.LehmannResolvent.Eigenbasis

set_option linter.style.header false

/-!
# Finite Lehmann sums in resolvent form

The susceptibility contains only the delayed response. Add the explicit variation
of the measured observable separately, as in Shimizu–Yuge (arXiv:1101.1585,
Eqs. (16)–(18)). Neither expression includes electric-field normalization.
-/

namespace QuantumTheory.Transport

open LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype ι]
variable
  (system : BoundedFreeSystem H)
  (data : EnergyEigenbasisLehmannData system ι)

/-- Finite retarded Lehmann sum without the contact term. -/
noncomputable def finiteLehmannResolventSum
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) : ℂ :=
  ∑ mn : ι × ι,
    lehmannResolventTerm
      system data measured source omega eta mn

/-- The retarded pole sum equals the causal susceptibility at positive switching rate. -/
theorem adiabaticFrequencyDomainSusceptibility_eq_finiteLehmannResolventSum
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (heta : 0 < eta) :
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data)
        measured source omega eta =
      finiteLehmannResolventSum system data measured source omega eta := by
  rw [adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_finite_sum
    system data measured source omega eta heta]
  unfold finiteLehmannResolventSum
  apply Finset.sum_congr rfl
  intro mn _
  exact eigenbasisTransitionData_frequencyTerm_eq_lehmannResolventTerm
    system data measured source omega eta heta.ne' mn

/-- Lehmann sum including the contact expectation. -/
noncomputable def finiteLehmannResolventResponse
    (channel : ResponseChannel H)
    (omega eta : ℝ) : ℂ :=
  finiteLehmannResolventSum
      system data channel.measured channel.source omega eta +
    eigenbasisNormalizedFunctional system data channel.observableVariation

/-- The infinite-time channel response is the retarded sum plus contact at fixed `η > 0`. -/
theorem infiniteTimeAdiabaticResponse_eq_lehmannResolvent
    (channel : ResponseChannel H)
    (omega eta : ℝ) (heta : 0 < eta) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) omega eta =
      finiteLehmannResolventResponse system data channel omega eta := by
  rw [ResponseChannel.infiniteTimeAdiabaticResponse, finiteLehmannResolventResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility,
    adiabaticFrequencyDomainSusceptibility_eq_finiteLehmannResolventSum
      system data channel.measured channel.source omega eta heta]

end
end QuantumTheory.Transport
