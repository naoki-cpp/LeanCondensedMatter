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
  ResponseChannel.ofDisplacement hbar (boundedHoppingHamiltonian K)
    (boundedOneBodyOperator D) B sourceValue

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
    c • ⁅boundedHoppingHamiltonian K, boundedOneBodyOperator D⁆ ∧
    HasAlgebraicDerivAt
      (fun A => c • ⁅boundedDirectionalPeierlsHamiltonian G source
        (hbar : ℂ) (q : ℂ) K A, boundedOneBodyOperator D⁆)
      (((1 : ℝ) : ℂ) • (c • ⁅-B, boundedOneBodyOperator D⁆)) 0
  constructor
  · rw [boundedDirectionalPeierlsHamiltonian_zero]
  · rw [Complex.ofReal_one, one_smul]
    exact hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_commutator_zero
      G source (hbar : ℂ) (q : ℂ) K c (boundedOneBodyOperator D)

/-- The unit-source charge-current response is the proper-current response of
the scalar one-body charge observable. Both the measured current and the
Peierls contact agree, not just the retarded kernel. The identity uses the
actual finite lattice position, not a momentum-diagonal position ansatz. -/
theorem boundedChargeResponseData_eq_properCurrent
    (system : BoundedFreeSystem (FiniteLatticeHilbertFock Site))
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (q : ℝ) :
    ({ measured := boundedDirectionalCurrent geometry measured (system.hbar : ℂ) (q : ℂ) K
       source := boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K
       observableVariation := boundedMixedDirectionalContact geometry measured source
         (system.hbar : ℂ) (q : ℂ) K } : ResponseChannel (FiniteLatticeHilbertFock Site)) =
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
    calc
      _ = (q : ℂ) • LinearMap.symmetrizedProduct (K := ℂ) X 1 :=
        (LinearMap.symmetrizedProductBilinear (K := ℂ) _ X).map_smul (q : ℂ) 1
      _ = _ := congrArg ((q : ℂ) • ·) (LinearMap.symmetrizedProduct_one_right (K := ℂ) X)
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
    let P : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) := ⁅K.operator, Y⁆
    have hcontact :
        boundedMixedDirectionalContact geometry measured source (system.hbar : ℂ) (q : ℂ) K =
          (-(c ^ 2)) • F ⁅P, X⁆ :=
      boundedMixedDirectionalContact_eq_doublePositionCommutator
        geometry measured source (system.hbar : ℂ) (q : ℂ) K
    have hsource : boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K =
        c • F P :=
      boundedDirectionalCurrent_eq_positionCommutator
        geometry source (system.hbar : ℂ) (q : ℂ) K
    have hL : F ⁅P, X⁆ = ⁅F P, F X⁆ := F.map_lie P X
    have hq : F ((q : ℂ) • X) = (q : ℂ) • F X := F.map_smul _ _
    have hcoeff : c ^ 2 = z * ((q : ℂ) * c) := by
      calc
        _ = (z * (q : ℂ)) ^ 2 := by rw [hz]
        _ = z * ((q : ℂ) * (z * (q : ℂ))) := by ring
        _ = _ := by rw [hz]
    rw [hcontact, hsource, hq, hL]
    simp only [neg_lie, smul_lie, lie_smul, smul_neg, smul_smul, neg_smul, hcoeff]
  have hproper :
      F (QuantumTheory.ConservationLaw.properCurrent system.hbar K.operator X ((q : ℂ) • 1)) =
        z • ⁅boundedHoppingHamiltonian K,
          F (LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1))⁆ :=
    QuantumTheory.ConservationLaw.map_heisenbergEvolution F system.hbar K.operator
      (LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1))
  unfold boundedProperCurrentDirectionalResponseChannel ResponseChannel.ofDisplacement
  change ResponseChannel.mk
      (boundedDirectionalCurrent geometry measured (system.hbar : ℂ) (q : ℂ) K)
      (boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K)
      (boundedMixedDirectionalContact geometry measured source (system.hbar : ℂ) (q : ℂ) K) =
    ResponseChannel.mk
      (z • ⁅boundedHoppingHamiltonian K,
        F (LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1))⁆)
      (boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K)
      ((((1 : ℝ) : ℂ) •
        (z • ⁅-boundedDirectionalCurrent geometry source (system.hbar : ℂ) (q : ℂ) K,
          F (LinearMap.symmetrizedProduct (K := ℂ) X ((q : ℂ) • 1))⁆)))
  rw [← hproper, hD, Complex.ofReal_one, one_smul, hJ, hC]

end
end Transport
end Fermionic
end SecondQuantization
