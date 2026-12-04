import LeanCondensedMatter.Transport.FiniteConductivityTable
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain

set_option linter.style.header false

/-!
# Conductivity evaluation data from an eigenbasis response channel

This adapter constructs scalar Lehmann data and the observable-variation expectation from
a supplied energy eigenbasis and response channel. It is independent of particle statistics,
Fock space, lattice geometry, and the physical realization of measured and source operators.
The scalar evaluator remains in `Transport.FiniteConductivityTable` without operator dependencies.
Physical use as electrical conductivity requires appropriate current/source conventions.
-/

namespace QuantumTheory.Transport

open LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar evaluation data for the measured/source operators and observable variation of a
supplied channel in an eigenbasis state. -/
noncomputable def finiteConductivityTableOfEigenbasis
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) : FiniteConductivityTable ι where
  lehmann := finiteLehmannTableOfEigenbasis system data channel.measured channel.source
  contact := eigenbasisNormalizedExpectation system data channel.observableVariation

/-- Generic table evaluation preserves the aggregate eigenbasis response, contact, and the
explicit volume/electric-field normalization. -/
theorem finiteConductivityTableValue_ofEigenbasis
    [Fintype ι]
    (volume : PositiveVolume)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (omega eta : ℝ) :
    finiteConductivityTableValue volume system.hbar omega eta
        (finiteConductivityTableOfEigenbasis system data channel) =
      (eigenbasisLehmannSeries system data channel.measured channel.source omega eta +
        eigenbasisNormalizedExpectation system data channel.observableVariation) *
        finiteVolumeConductivityNormalization volume omega eta := by
  unfold finiteConductivityTableValue finiteConductivityTableOfEigenbasis
  rw [finiteLehmannTableResponse_ofEigenbasis]

/-- At positive switching rate the normalized infinite-observation-time response
of any channel in a finite eigenbasis state is exactly its scalar conductivity
table evaluation (the finite Kubo–Greenwood representation).
No current realization or particle statistics enters the identity. -/
theorem infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable
    [Fintype ι]
    (volume : PositiveVolume)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar (eigenbasisNormalizedExpectation system data) ω η) =
      finiteConductivityTableValue volume system.hbar ω η
        (finiteConductivityTableOfEigenbasis system data channel) := by
  rw [finiteVolumeConductivityFromVectorPotential, finiteConductivityTableValue_ofEigenbasis,
    ResponseChannel.infiniteTimeAdiabaticResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
      system data _ _ ω η hη]

end
end QuantumTheory.Transport
