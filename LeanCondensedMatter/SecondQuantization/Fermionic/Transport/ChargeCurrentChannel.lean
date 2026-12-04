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

end
end Transport
end Fermionic
end SecondQuantization
