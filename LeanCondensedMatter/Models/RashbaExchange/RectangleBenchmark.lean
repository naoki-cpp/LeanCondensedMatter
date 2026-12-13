import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.GeometricCurrent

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
open SecondQuantization SecondQuantization.Fermionic SecondQuantization.Fermionic.Lattice SecondQuantization.Fermionic.Transport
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

theorem hopping_isSelfAdjoint : IsSelfAdjoint (boundedHoppingHamiltonian hopping) :=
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

/-- Proper spin conductivity for y flow, z spin and x electric source at
the specified positive switching rate. This is the physical Fock response,
including the Peierls contact term. -/
def conductivityYX : ℂ :=
  let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
  let ψ : ↥(Metric.sphere (0 : OneParticleSpace) 1) :=
    ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
      data.basis.orthonormal.1 occupied⟩
  let many := finiteHoppingFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)
  let channel := ResponseChannel.ofDisplacement 1 many.hamiltonian.1
    (boundedOneBodyOperator (LinearMap.symmetrizedProduct (K := ℂ)
      (SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ))
      (spinOneBodyLinear 1 (SpinHalf.cartesianBasisVector .z))))
    (boundedDirectionalCurrent (spinfulGeometry geometry) 1 1 hopping (LinearMap.fst ℝ ℝ ℝ)) 1
  QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential
    ⟨6, by norm_num⟩ (7 / 10) (1 / 5)
    (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation (SpinfulMode Site)))
      (oneParticleFockState (Site := SpinfulMode Site) ψ)).toNormalizedFunctional (7 / 10) (1 / 5))

/-- The same physical benchmark splits into the one-body conventional spin
current and torque dipole, each with its own source-induced contact.
The symmetric product is formed before the Fock lift. -/
theorem conductivityYX_eq_conventional_add_torque :
    let X := SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ)
    let m := spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector .z)
    let B := QuantumTheory.PeierlsPhase.peierlsCoupling 1 1 •
      ⁅hopping, SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.fst ℝ ℝ ℝ)⁆
    let F := boundedOneBodyOperator (Site := SpinfulMode Site)
    let many := finiteHoppingFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
    let ψ : ↥(Metric.sphere (0 : OneParticleSpace) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    let J := fun k => F (ConservationLaw.conventionalCurrent
      (ConservationLaw.heisenbergDerivation 1 k X) m)
    let P := fun k => F (LinearMap.symmetrizedProduct (K := ℂ)
      X (ConservationLaw.heisenbergDerivation 1 k m))
    let σ := fun channel : ResponseChannel (Common.FiniteHilbertFock (Occupation (SpinfulMode Site))) =>
      QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential
        ⟨6, by norm_num⟩ (7 / 10) (1 / 5)
        (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1
          (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation (SpinfulMode Site)))
            (oneParticleFockState (Site := SpinfulMode Site) ψ)).toNormalizedFunctional (7 / 10) (1 / 5))
    conductivityYX =
      σ { measured := J hopping, source := F B, observableVariation := J (-B) } +
      σ { measured := P hopping, source := F B, observableVariation := P (-B) } := by
  intro X m B F many data ψ J P σ
  have hB : F B = boundedDirectionalCurrent
      (spinfulGeometry geometry) 1 1 hopping (LinearMap.fst ℝ ℝ ℝ) :=
    F.map_smul _ _
  have h := QuantumTheory.Transport.properCurrentConductivity_eq_add
    ⟨6, by norm_num⟩ many
    (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation (SpinfulMode Site)))
        (oneParticleFockState (Site := SpinfulMode Site) ψ)).toNormalizedFunctional
    F hopping X m B rfl (7 / 10) (1 / 5) (by norm_num)
  have hhbar : many.hbar = 1 := rfl
  change σ (ResponseChannel.ofDisplacement 1 many.hamiltonian.1
      (F (LinearMap.symmetrizedProduct (K := ℂ) X m))
      (boundedDirectionalCurrent (spinfulGeometry geometry) 1 1 hopping
        (LinearMap.fst ℝ ℝ ℝ)) 1) = _
  rw [← hB]
  simpa only [hhbar] using h

/-- The actual benchmark conductivity is the one-particle Lehmann response
of the centered displacement and geometric charge source. -/
theorem conductivityYX_eq_finiteLehmannTable :
    let K := hopping
    let D := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv
      (LinearMap.symmetrizedProduct (K := ℂ)
        (SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ))
        (spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector .z)))
    let B := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv
      (QuantumTheory.PeierlsPhase.peierlsCoupling 1 1 •
        ⁅K, SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.fst ℝ ℝ ℝ)⁆)
    conductivityYX = -finiteLehmannTableResponse 1 (7 / 10) (1 / 5)
      (finiteLehmannTableOfEigenbasis system
        (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied) D B) / 6 := by
  intro K D B
  let many := finiteHoppingFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)
  let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
  have hH : many.hamiltonian.1 = finiteSecondQuantization system.hamiltonian.1 :=
    (finiteSecondQuantization_ofAlgebraic hopping).symm
  have hD : finiteSecondQuantization D = boundedOneBodyOperator
      (LinearMap.symmetrizedProduct (K := ℂ)
        (SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ))
        (spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector .z))) :=
    finiteSecondQuantization_ofAlgebraic _
  have hB : finiteSecondQuantization B = boundedDirectionalCurrent
      (spinfulGeometry geometry) 1 1 hopping (LinearMap.fst ℝ ℝ ℝ) := by
    exact (finiteSecondQuantization_ofAlgebraic _).trans
      (map_smul (boundedOneBodyOperator (Site := SpinfulMode Site)) _ _)
  have hoccupied : data.probability occupied = 1 := by
    simp [data, EnergyEigenbasisLehmannData.ofSingleOccupied]
  have h := displacementConductivity_oneParticleFock_eq_finiteLehmannTable
    ⟨6, by norm_num⟩ system many hH rfl data occupied hoccupied D B
    (7 / 10) (1 / 5) (by norm_num)
  dsimp only at h
  rw [hD, hB] at h
  exact h

end RectangleBenchmark
end
end QuantumTheory.Models.RashbaExchange
