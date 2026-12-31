import LeanCondensedMatter.Models.RashbaExchange.FiniteMomentumSpinResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse

set_option linter.style.header false

/-!
# A singly occupied Rashba momentum grid

The same sampled Hamiltonian supplies a stationary one-electron state and the ordered
Lehmann table for the conventional spin-current / signed-charge channel. The contact
operator stays on Fock space: it need not be the lift of a one-body operator. The
result evaluates the vector-potential response, before division by the volume and
electric-field factor. No filling rule, nonzero spin Hall value or DC limit is assumed.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.LinearResponse QuantumTheory.SpinfulModes
open SecondQuantization SecondQuantization.Fermionic SecondQuantization.Fermionic.Transport
open SecondQuantization.Fermionic.AlgebraicFock (finiteSecondQuantization_ofAlgebraic)

noncomputable section

variable {Grid : Type*} [LinearOrder Grid] [Fintype Grid]

local notation "Mode" => SpinfulMode Grid
local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)

/-- The finite Fock response can be evaluated in a prescribed eigenframe, not just in
the spectral theorem's arbitrary basis inside degenerate eigenspaces. -/
theorem finiteRashbaMomentum_response_of_occupied_eigenbasis {ι : Type*} [Fintype ι]
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ) (hbar : ℝ) (hhbar : 0 < hbar)
    (data : EnergyEigenbasisLehmannData (finiteHoppingOneParticleFreeSystem
      (finiteRashbaMomentumHamiltonian params momentum)
      (finiteRashbaMomentumFockHamiltonian_selfAdjoint params momentum) hbar hhbar) ι)
    (occupied : ι) (hocc : data.probability occupied = 1)
    (spinScale : ℝ) (component : SpinHalf.SpinSpace) (measured source : Fin 2) (q : ℝ)
    (contact : Fock →L[ℂ] Fock) (ω η : ℝ) (hη : 0 < η) :
    let K := finiteRashbaMomentumHamiltonian params momentum
    let one := finiteHoppingOneParticleFreeSystem K
      (finiteRashbaMomentumFockHamiltonian_selfAdjoint params momentum) hbar hhbar
    let many := finiteRashbaMomentumFreeSystem params momentum hbar hhbar
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Mode) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    let ρ := (QuantumTheory.pure (H := Fock) (oneParticleFockState ψ)).expectation
    let J := ConservationLaw.conventionalCurrent (finiteRashbaMomentumVelocity params momentum measured)
      (spinOneBodyLinear spinScale component)
    let B := (q : ℂ) • finiteRashbaMomentumVelocity params momentum source
    let F := Common.finiteHilbertOperatorAlgEquiv (Config := Mode)
    IsStationary (freePropagatorGroup many) ρ ∧
      (finiteRashbaMomentumSpinChargeChannel params momentum spinScale component measured source q contact
        ).infiniteTimeAdiabaticResponse (freePropagatorGroup many) many.hbar ρ ω η
          (adiabaticIntegrable_of_bounded_pos many ρ _ _ ω η hη).lag =
        finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) ω η (finiteLehmannTableOfEigenbasis one data (F J) (F B)) +
          ρ contact := by
  intro K one many ψ ρ J B F
  have hH := boundedOneBodyOperator_apply_oneParticle K
  refine ⟨isStationary_oneParticleFockState one many hH ψ (data.energy occupied)
    (data.hamiltonian_apply_basis occupied), ?_⟩
  have h := adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable
    one many hH rfl data occupied hocc
    (F J) (F B) ω η hη
  dsimp only at h
  rw [finiteSecondQuantization_ofAlgebraic J, finiteSecondQuantization_ofAlgebraic B] at h
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  rw [infiniteTimeAdiabaticTransform_commutator_eq_susceptibility _ _ _ _ _ _ _
      (adiabaticIntegrable_of_bounded_pos many ρ _ _ ω η hη).integrable]
  exact congrArg (· + ρ contact) h


/-- Occupy one spectral orbital of the sampled Hamiltonian and embed it into full Fock
space. Its pure state is stationary. At positive switching rate the response of the
actual finite-grid channel is the measured-first one-body Lehmann sum plus the expectation
of the supplied contact, with the same state in both terms. In a degenerate eigenspace the
chosen orbital refers to the spectral theorem's eigenbasis; no uniqueness is asserted. -/
theorem finiteRashbaMomentum_singleOccupied_response
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ) (hbar : ℝ) (hhbar : 0 < hbar)
    (occupied : Fin (Module.finrank ℂ (EuclideanSpace ℂ Mode)))
    (spinScale : ℝ) (component : SpinHalf.SpinSpace) (measured source : Fin 2) (q : ℝ)
    (contact : Fock →L[ℂ] Fock) (ω η : ℝ) (hη : 0 < η) :
    let K := finiteRashbaMomentumHamiltonian params momentum
    let one := finiteHoppingOneParticleFreeSystem K
      (finiteRashbaMomentumFockHamiltonian_selfAdjoint params momentum) hbar hhbar
    let many := finiteRashbaMomentumFreeSystem params momentum hbar hhbar
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied one occupied
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Mode) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    let ρ := (QuantumTheory.pure (H := Fock) (oneParticleFockState ψ)).expectation
    let J := ConservationLaw.conventionalCurrent (finiteRashbaMomentumVelocity params momentum measured)
      (spinOneBodyLinear spinScale component)
    let B := (q : ℂ) • finiteRashbaMomentumVelocity params momentum source
    let F := Common.finiteHilbertOperatorAlgEquiv (Config := Mode)
    IsStationary (freePropagatorGroup many) ρ ∧
      (finiteRashbaMomentumSpinChargeChannel params momentum spinScale component measured source q contact
        ).infiniteTimeAdiabaticResponse (freePropagatorGroup many) many.hbar ρ ω η
          (adiabaticIntegrable_of_bounded_pos many ρ _ _ ω η hη).lag =
        finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) ω η (finiteLehmannTableOfEigenbasis one data (F J) (F B)) +
          ρ contact := by
  exact finiteRashbaMomentum_response_of_occupied_eigenbasis params momentum hbar hhbar
    (.ofSingleOccupied _ occupied) occupied (by simp)
    spinScale component measured source q contact ω η hη

end
end QuantumTheory.Models.RashbaExchange
