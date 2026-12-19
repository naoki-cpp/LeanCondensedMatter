import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.Math.Geometry.SiteCoordinates

set_option linter.style.header false

/-! # Centered open 2 × 3 Rashba benchmark

The same geometry and parameters as the numerical reference, with one electron
in a lowest-energy orbital. The spectral theorem orders the energies in
descending order, so the last index is occupied. The spin observable uses
`spinScale = 1` in the API `S_z = spinScale * σ_z / 2`, i.e. physical
spin `σ_z / 2` as in the reference. No bulk or DC limit is taken.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulModes QuantumTheory.LinearResponse
open SecondQuantization SecondQuantization.Fermionic SecondQuantization.Fermionic.Transport
open SecondQuantization.Fermionic.AlgebraicFock (finiteSecondQuantization
  finiteSecondQuantization_ofAlgebraic)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace RectangleBenchmark

/-- Spatial sites of the open two-by-three rectangle. -/
abbrev Site := RectangularSite 2 3

/-- One-particle Hilbert space including the two spin modes at each spatial site. -/
abbrev OneParticleSpace := EuclideanSpace ℂ (SpinfulMode Site)

/-- Center the open rectangle at (1/2, 1). -/
def geometry : Site → (ℝ × ℝ) := fun x => (((ofLex x).1.val : ℝ) - 1 / 2, ((ofLex x).2.val : ℝ) - 1)

/-- With unit spacing and hbar these give hopping t = 1 and SOC c = 1/2. -/
def params : HamiltonianParameters := ⟨1 / 2, 1, 1 / 2⟩

/-- The actual finite Hermitian hopping used in both Hilbert-space realizations. -/
def hopping : (SpinfulMode Site →₀ ℂ) →ₗ[ℂ] (SpinfulMode Site →₀ ℂ) :=
  realSpaceRashbaHopping geometry (rectangularRashbaBonds params 1 1)
    (fun _ => 4) (fun _ => 1 / 2)

theorem hopping_isSelfAdjoint : IsSelfAdjoint (boundedOneBodyOperator hopping) :=
  realSpaceRashbaHamiltonian_isSelfAdjoint geometry (rectangularRashbaBonds params 1 1)
    (fun _ => 4) (fun _ => 1 / 2)

/-- Actual one-particle Hamiltonian of the centered rectangle. -/
def system : BoundedFreeSystem OneParticleSpace :=
  finiteHoppingOneParticleFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)

/-- The final index of the descending finite spectral ordering. -/
def occupied : Fin (Module.finrank ℂ OneParticleSpace) :=
  ⟨Module.finrank ℂ OneParticleSpace - 1, by
    have h := Module.finrank_pos (R := ℂ) (M := OneParticleSpace)
    omega⟩

/-- The selected energy really is minimal among the entire one-particle spectrum. -/
theorem occupied_energy_min (i : Fin (Module.finrank ℂ OneParticleSpace)) :
    (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied).energy occupied ≤
      (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied).energy i := by
  have hi : i ≤ occupied := by
    change i.val ≤ Module.finrank ℂ OneParticleSpace - 1
    have h := i.isLt
    omega
  exact system.hamiltonian.2.isSymmetric.eigenvalues_antitone rfl hi

local notation "Fock" => Common.FiniteHilbertFock (Occupation (SpinfulMode Site))
local notation "Xy" => SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ)
local notation "Sz" => spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector InternalSpace.PauliAxis.z)

private abbrev many := finiteHoppingFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)

/-- One-body x-directed charge source, with unit charge and ℏ. -/
def chargeSourceX : Module.End ℂ (SpinfulMode Site →₀ ℂ) :=
  ConservationLaw.heisenbergDerivation 1 hopping
    (SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.fst ℝ ℝ ℝ))

/-- Symmetrized y spin displacement, formed before the Fock lift.
Its derivative is the proper current [Shi et al., Eq. (5)](https://arxiv.org/pdf/cond-mat/0503505#page=2). -/
def spinDisplacementY : Module.End ℂ (SpinfulMode Site →₀ ℂ) :=
  LinearMap.symmetrizedProduct (K := ℂ) Xy Sz

private def occupiedExpectation : NormalizedFunctional (Fock →L[ℂ] Fock) :=
  let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
  let ψ : ↥(Metric.sphere (0 : OneParticleSpace) 1) :=
    ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
      data.basis.orthonormal.1 occupied⟩
  (QuantumTheory.pure (H := Fock) (oneParticleFockState (Site := SpinfulMode Site) ψ)).toNormalizedFunctional

/-- Evaluate a contact-inclusive channel in the selected one-electron state
at the benchmark volume, frequency and positive switching rate. -/
def channelConductivity (channel : ResponseChannel Fock) : ℂ :=
  QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential
    ⟨6, by norm_num⟩ (7 / 10) (1 / 5)
    (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1 occupiedExpectation (7 / 10) (1 / 5))

/-- Proper spin conductivity for y flow, z spin and x electric source, including
the Peierls contact term. -/
def conductivityYX : ℂ :=
  channelConductivity (ResponseChannel.ofDisplacement 1 many.hamiltonian.1
    (boundedOneBodyOperator spinDisplacementY) (boundedOneBodyOperator chargeSourceX) 1)

/-- The same physical benchmark splits into the one-body conventional spin
current and torque dipole, each with its own source-induced contact. -/
theorem conductivityYX_eq_conventional_add_torqueDipole :
    let F := boundedOneBodyOperator (Site := SpinfulMode Site)
    let j := fun k => F (ConservationLaw.conventionalCurrent
      (ConservationLaw.heisenbergDerivation 1 k Xy) Sz)
    let Pτ := fun k => F (LinearMap.symmetrizedProduct (K := ℂ)
      Xy (ConservationLaw.heisenbergDerivation 1 k Sz))
    conductivityYX =
      channelConductivity
        { measured := j hopping, source := F chargeSourceX, observableVariation := j (-chargeSourceX) } +
      channelConductivity
        { measured := Pτ hopping, source := F chargeSourceX, observableVariation := Pτ (-chargeSourceX) } := by
  exact QuantumTheory.Transport.properCurrentConductivity_eq_transport_add_sourceMoment
    ⟨6, by norm_num⟩ many occupiedExpectation boundedOneBodyOperator hopping Xy Sz chargeSourceX rfl
    (7 / 10) (1 / 5) (by norm_num)

/-- The actual benchmark conductivity is the one-particle Lehmann response
of the centered displacement and geometric charge source. -/
theorem conductivityYX_eq_finiteLehmannTable :
    let F := Common.finiteHilbertOperatorAlgEquiv (Config := SpinfulMode Site)
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
    conductivityYX = -finiteLehmannTableResponse 1 (7 / 10) (1 / 5)
      (finiteLehmannTableOfEigenbasis system data (F spinDisplacementY) (F chargeSourceX)) / 6 := by
  intro F data
  have h := displacementConductivity_oneParticleFock_eq_finiteLehmannTable
    ⟨6, by norm_num⟩ system many (finiteSecondQuantization_ofAlgebraic hopping).symm rfl data occupied
    (by simp [data, EnergyEigenbasisLehmannData.ofSingleOccupied])
    (F spinDisplacementY) (F chargeSourceX) (7 / 10) (1 / 5) (by norm_num)
  have hD : finiteSecondQuantization (F spinDisplacementY) = boundedOneBodyOperator spinDisplacementY :=
    finiteSecondQuantization_ofAlgebraic _
  have hB : finiteSecondQuantization (F chargeSourceX) = boundedOneBodyOperator chargeSourceX :=
    finiteSecondQuantization_ofAlgebraic _
  dsimp only at h
  rw [hD, hB] at h
  exact h

end RectangleBenchmark
end
end QuantumTheory.Models.RashbaExchange
