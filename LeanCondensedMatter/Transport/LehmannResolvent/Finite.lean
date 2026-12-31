import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.GreenFunction.Spectral

import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime

set_option linter.style.header false

/-!
# Retarded resolvent of a finite Lehmann response

For the perturbation `−F B`, use `(pₙ − pₘ) Aₘₙ Bₙₘ` with the denominator
`Eₘ − Eₙ + ℏ(ω + iη)`; compare Rostami et al. (arXiv:2102.04425,
Eqs. (5), (7), (39)–(41)) with the opposite source sign.
Only the causal identification requires `η > 0`. Each transition uses one
resolvent, not the static Bastin current trace with energy derivatives
(Bonbien–Manchon, arXiv:2005.04678, Eq. (5)). The finite sum below is
the delayed response; add the explicit variation of the measured observable
separately (Shimizu–Yuge, arXiv:1101.1585, Eqs. (16)–(18)).
Neither expression includes electric-field normalization.
-/

namespace QuantumTheory.Transport

open LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable
  (system : BoundedFreeSystem H)
  (data : EnergyEigenbasisLehmannData system ι)

/-- Ordered matrix elements and the diagonal retarded resolvent at the shifted energy. -/
noncomputable def lehmannResolventFactor
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (mn : ι × ι) : ℂ :=
  inner ℂ (data.basis mn.1) (measured (data.basis mn.2)) *
    inner ℂ (data.basis mn.2) (source (data.basis mn.1)) *
    inner ℂ (data.basis mn.2)
      (retardedResolvent system.hamiltonian.1
        (data.energy mn.1 + system.hbar * omega)
        (system.hbar * eta)
        (data.basis mn.2))

/-- One retarded Lehmann transition including its occupation difference. -/
noncomputable def lehmannResolventTerm
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (mn : ι × ι) : ℂ :=
  -(((data.probability mn.1 - data.probability mn.2 : ℝ) : ℂ)) *
    lehmannResolventFactor
      system data measured source omega eta mn

/-- The scalar frequency term agrees with the operator resolvent for either sign of nonzero
broadening. Only the positive sign gives the causal susceptibility. -/
theorem eigenbasisTransitionData_frequencyTerm_eq_lehmannResolventTerm
    (measured source : H →L[ℂ] H)
    (omega eta : ℝ) (heta : eta ≠ 0) (mn : ι × ι) :
    (eigenbasisTransitionData system data measured source mn).frequencyTerm omega eta =
      lehmannResolventTerm
        system data measured source omega eta mn := by
  have hhbar : system.hbar ≠ 0 := ne_of_gt system.hbar_pos
  have hregulator : system.hbar * eta ≠ 0 := mul_ne_zero hhbar heta
  have hpole := spectralParameterOfRegulator_sub_real_ne_zero
    (data.energy mn.1 + system.hbar * omega) (system.hbar * eta) (data.energy mn.2) hregulator
  rw [eigenbasisTransitionData, orderedLehmannTransitionData_frequencyTerm_eq_energy
    _ _ _ _ _ _ _ _ _ hhbar]
  unfold lehmannResolventTerm lehmannResolventFactor
  rw [retardedResolvent, spectralResolvent_retarded_ofRegulator,
    resolvent_spectralParameterOfRegulator_apply_eigenvector _ system.hamiltonian.2
      (data.hamiltonian_apply_basis mn.2) _ _ hregulator, inner_smul_right,
    show ((data.energy mn.1 - data.energy mn.2 : ℝ) : ℂ) +
      (system.hbar : ℂ) * (omega : ℂ) + Complex.I * ((system.hbar : ℂ) * (eta : ℂ)) =
      spectralParameterOfRegulator
        (data.energy mn.1 + system.hbar * omega)
        (system.hbar * eta) - (data.energy mn.2 : ℂ) by
    apply Complex.ext <;> simp; ring]
  rw [Complex.simplePoleFinitePart_eq_div _ _ hpole]
  simp only [inner_self_eq_norm_sq_to_K, data.basis.orthonormal.norm_eq_one, one_pow,
    RCLike.ofReal_one, mul_one, ← Complex.ofReal_neg, neg_sub, div_eq_mul_inv, mul_assoc]


variable [Fintype ι]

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
        ((eigenbasisDensityOperator system data).expectation)
        measured source omega eta (adiabaticIntegrable_of_bounded_pos system _ _ _ _ _ heta).integrable =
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
    (eigenbasisDensityOperator system data).expectation channel.observableVariation

/-- The infinite-time channel response is the retarded sum plus contact at fixed `η > 0`. -/
theorem infiniteTimeAdiabaticResponse_eq_lehmannResolvent
    (channel : ResponseChannel H)
    (omega eta : ℝ) (heta : 0 < eta) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) omega eta
        (adiabaticIntegrable_of_bounded_pos system _ _ _ omega eta heta).lag =
      finiteLehmannResolventResponse system data channel omega eta := by
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  rw [finiteLehmannResolventResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility _ _ _ _ _ _ _
      (adiabaticIntegrable_of_bounded_pos system (eigenbasisDensityOperator system data).expectation
        channel.measured channel.source omega eta heta).integrable,
    adiabaticFrequencyDomainSusceptibility_eq_finiteLehmannResolventSum
      system data channel.measured channel.source omega eta heta]

end
end QuantumTheory.Transport
