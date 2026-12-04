import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.GeometricPeierls
import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel

set_option linter.style.header false

/-!
# Fermionic current response channels

This module packages the continuity-derived charge current and proper currents of arbitrary
fixed one-body observables, with their Peierls contact variations, as response channels. It performs no time integration or
frequency transformation. Consumers supply the dynamics and expectation to the general response
operations, and attach physical volume and electric-field normalization separately.
-/

namespace SecondQuantization
namespace Fermionic
namespace Transport

open _root_.SecondQuantization.Fermionic.Lattice
open QuantumTheory.LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Site E : Type*}
variable [LinearOrder Site] [Fintype Site]
variable [AddCommGroup E] [Module ℝ E]

/-- Mixed charge-current response channel: independent measured and Peierls-source
directions, with the contact fixed by the mixed Peierls derivative. -/
noncomputable def boundedMixedDirectionalResponseChannel
    (system : QuantumTheory.LinearResponse.BoundedFreeSystem
      (FiniteLatticeHilbertFock Site))
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q : ℝ) :
    QuantumTheory.LinearResponse.ResponseChannel (FiniteLatticeHilbertFock Site) where
  measured := boundedDirectionalCurrent geometry measured
    (system.hbar : ℂ) (q : ℂ) K
  source := boundedDirectionalCurrent geometry source
    (system.hbar : ℂ) (q : ℂ) K
  observableVariation := boundedMixedDirectionalContact geometry measured source
    (system.hbar : ℂ) (q : ℂ) K

/-- The existing directional channel is the diagonal mixed channel. -/
noncomputable def boundedDirectionalResponseChannel
    (system : QuantumTheory.LinearResponse.BoundedFreeSystem
      (FiniteLatticeHilbertFock Site))
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q : ℝ) :
    QuantumTheory.LinearResponse.ResponseChannel (FiniteLatticeHilbertFock Site) :=
  boundedMixedDirectionalResponseChannel system geometry direction direction K q

/-- Proper-current/charge response for an arbitrary fixed one-body observable
on a finite hopping lattice. The contact coefficient includes the source profile at observation
time, as required by `ResponseChannel.observableVariation`. Set
`sourceValue = f t` for `causalResponse` with profile `f` at observation time
`t`, and `sourceValue = 1` for source-normalized frequency or Lehmann response.
Use free dynamics from the same hopping Hamiltonian and the same positive
physical hbar. The displacement is symmetrized before second quantization. -/
noncomputable def boundedProperCurrentDirectionalResponseChannel
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site)
    (hbar q : ℝ) (m : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (sourceValue : ℝ) :
    ResponseChannel (FiniteLatticeHilbertFock Site) :=
  let X := geometry.directionalPosition measured
  let D := LinearMap.symmetrizedProduct (K := ℂ) X m
  let B := boundedDirectionalCurrent geometry source
    (hbar : ℂ) (q : ℂ) K
  { measured := boundedOneBodyOperator
      (QuantumTheory.ConservationLaw.properCurrent hbar K.operator X m)
    source := B
    observableVariation := (sourceValue : ℂ) •
      (QuantumTheory.ConservationLaw.heisenbergScale hbar • ⁅-B, boundedOneBodyOperator D⁆) }

/-- At zero Peierls source the measured derivative is exactly the current
stored in the channel. Its first source derivative is the stored contact
for unit source profile; no independent contact observable is assumed. -/
theorem boundedProperCurrentDirectionalResponseChannel_peierls
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site)
    (hbar q : ℝ) (m : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    let D := boundedOneBodyOperator (LinearMap.symmetrizedProduct (K := ℂ)
      (geometry.directionalPosition measured)
      m)
    let channel := boundedProperCurrentDirectionalResponseChannel
      geometry measured source K hbar q m 1
    let J := fun A : ℂ => QuantumTheory.ConservationLaw.heisenbergScale hbar •
      ⁅boundedDirectionalPeierlsHamiltonian geometry source
        (hbar : ℂ) (q : ℂ) K A, D⁆
    J 0 = channel.measured ∧ HasAlgebraicDerivAt J channel.observableVariation 0 := by
  let X := geometry.directionalPosition measured
  let D := LinearMap.symmetrizedProduct (K := ℂ) X m
  let c := QuantumTheory.ConservationLaw.heisenbergScale hbar
  let G := geometry
  let B := boundedDirectionalCurrent G source (hbar : ℂ) (q : ℂ) K
  change c • ⁅boundedDirectionalPeierlsHamiltonian G source
      (hbar : ℂ) (q : ℂ) K 0, boundedOneBodyOperator D⁆ =
    boundedOneBodyOperator (QuantumTheory.ConservationLaw.properCurrent hbar K.operator X m) ∧
    HasAlgebraicDerivAt
      (fun A => c • ⁅boundedDirectionalPeierlsHamiltonian G source
        (hbar : ℂ) (q : ℂ) K A, boundedOneBodyOperator D⁆)
      (((1 : ℝ) : ℂ) • (c • ⁅-B, boundedOneBodyOperator D⁆)) 0
  constructor
  · rw [boundedDirectionalPeierlsHamiltonian_zero]
    exact (QuantumTheory.ConservationLaw.map_heisenbergEvolution
      (boundedOneBodyOperator (Site := Site)) hbar K.operator D).symm
  · rw [Complex.ofReal_one, one_smul]
    exact hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_commutator_zero
      G source (hbar : ℂ) (q : ℂ) K c (boundedOneBodyOperator D)

/-- The unit-source charge-current response is the proper-current response of
the scalar one-body charge observable. Both the measured current and the
Peierls contact agree, not just the retarded kernel. The identity uses the
actual finite lattice position, not a momentum-diagonal position ansatz. -/
theorem boundedMixedDirectionalResponseChannel_eq_properCurrent
    (system : BoundedFreeSystem (FiniteLatticeHilbertFock Site))
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q : ℝ) :
    boundedMixedDirectionalResponseChannel system geometry measured source K q =
      boundedProperCurrentDirectionalResponseChannel geometry measured source K
        system.hbar q ((q : ℂ) • 1) 1 := by
  let X := geometry.directionalPosition measured
  let Y := geometry.directionalPosition source
  let c := QuantumTheory.PeierlsPhase.peierlsCoupling (system.hbar : ℂ) (q : ℂ)
  let z := QuantumTheory.ConservationLaw.heisenbergScale system.hbar
  let F := boundedOneBodyOperator (Site := Site)
  have hz : z * (q : ℂ) = c := by
    dsimp [z, c, QuantumTheory.ConservationLaw.heisenbergScale,
      QuantumTheory.PeierlsPhase.peierlsCoupling]
    ring
  have hD : LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1) = (q : ℂ) • X := by
    change LinearMap.symmetrizedProductBilinear (K := ℂ) _ X ((q : ℂ) • 1) = _
    rw [map_smul, LinearMap.symmetrizedProduct_one_right]
  have hJ : boundedDirectionalCurrent geometry measured (system.hbar : ℂ) (q : ℂ) K =
      F (QuantumTheory.ConservationLaw.properCurrent system.hbar K.operator X ((q : ℂ) • 1)) := by
    rw [boundedDirectionalCurrent_eq_positionCommutator,
      QuantumTheory.ConservationLaw.properCurrent, hD,
      QuantumTheory.ConservationLaw.heisenbergEvolution_apply]
    change c • F ⁅K.operator, X⁆ = F (z • ⁅K.operator, (q : ℂ) • X⁆)
    rw [lie_smul, map_smul, map_smul, smul_smul, hz]
  have hC : boundedMixedDirectionalContact geometry measured source (system.hbar : ℂ) (q : ℂ) K =
      z • ⁅-boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K,
        F ((q : ℂ) • X)⁆ := by
    rw [boundedMixedDirectionalContact_eq_doublePositionCommutator,
      boundedDirectionalCurrent_eq_positionCommutator]
    change (-c ^ 2) • F ⁅⁅K.operator, Y⁆, X⁆ =
      z • ⁅-(c • F ⁅K.operator, Y⁆), F ((q : ℂ) • X)⁆
    rw [map_smul, neg_smul, smul_lie, lie_smul, ← LieHom.map_lie]
    simp only [smul_smul]
    have hcoeff : -c ^ 2 = z * (-c * (q : ℂ)) := by
      calc
        _ = -(z * (q : ℂ)) ^ 2 := by rw [hz]
        _ = z * (-(z * (q : ℂ)) * (q : ℂ)) := by ring
        _ = _ := by rw [hz]
    rw [hcoeff]
  unfold boundedMixedDirectionalResponseChannel boundedProperCurrentDirectionalResponseChannel
  change { measured := boundedDirectionalCurrent geometry measured (system.hbar : ℂ) (q : ℂ) K
           source := boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K
           observableVariation := boundedMixedDirectionalContact geometry measured source
             (system.hbar : ℂ) (q : ℂ) K } =
    { measured := F (QuantumTheory.ConservationLaw.properCurrent system.hbar K.operator X ((q : ℂ) • 1))
      source := boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K
      observableVariation := (((1 : ℝ) : ℂ) •
        (z • ⁅-boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K,
          F (LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1))⁆)) }
  rw [hD, Complex.ofReal_one, one_smul, hJ, hC]

end
end Transport
end Fermionic
end SecondQuantization
