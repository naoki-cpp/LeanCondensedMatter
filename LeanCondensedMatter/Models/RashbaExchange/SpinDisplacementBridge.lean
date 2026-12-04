import LeanCondensedMatter.Models.RashbaExchange.FiniteMomentumSpinResponse
import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.QuantumTheory.ConservationLaw

set_option linter.style.header false

/-!
# Rashba spin displacement: conditional proper-current bridge (R4)

The generic `properCurrent` identity gives, for any one-body
position-like observable `X` and spin observable `S(n)`,

```text
properCurrent(ℏ,H,X,S(n)) = {δ_H(X),S(n)}/2 + {X,δ_H(S(n))}/2.
```

We specialize that existing theorem to the *actual* finite Rashba momentum-grid
Hamiltonian and spin operator and transport it to the full finite Fock space.
The second contribution is the torque-dipole operator.

A finite sample of momentum points does **not** itself provide a physical position
operator. Identifying `δ_H(X)` with the momentum-derivative velocity is therefore
an explicit hypothesis, never silently inferred from a grid coordinate.
In particular, none of these identities proves the local torque-divergence or
boundary conditions needed to interpret the result as a locally conserved
Shi--Zhang--Xiao--Niu proper spin current. The distinct localization correction
`ConservationLaw.localizationCorrectionCurrentFlux` is not equated to a torque dipole.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulLattice
open QuantumTheory.ConservationLaw
open SecondQuantization.Fermionic.Lattice

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Grid : Type*} [Fintype Grid]

/-- The conditional proper-current decomposition survives the canonical finite
Fock lift. The conventional contribution is the *existing* boundedSpinCurrentLinear,
and the remaining observable is a bounded torque dipole. -/
theorem finiteRashbaMomentumSpinDisplacement_fock_decomposition
    [LinearOrder Grid]
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (hbar spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (direction : Fin 2)
    (position : (SpinfulSite Grid →₀ ℂ) →ₗ[ℂ] (SpinfulSite Grid →₀ ℂ))
    (hvelocity :
      heisenbergEvolution hbar
        (finiteRashbaMomentumHamiltonian params momentum) position =
      finiteRashbaMomentumVelocity params momentum direction) :
    boundedOneBodyOperator
        (properCurrent hbar
          (finiteRashbaMomentumHamiltonian params momentum)
          position (spinOneBodyLinear spinScale component)) =
      SecondQuantization.Fermionic.Transport.boundedSpinCurrentLinear
          (finiteRashbaMomentumVelocity params momentum direction)
          spinScale component +
        boundedOneBodyOperator
          (LinearMap.symmetrizedProduct (K := ℂ) position
            (heisenbergEvolution hbar
              (finiteRashbaMomentumHamiltonian params momentum)
              (spinOneBodyLinear spinScale component))) := by
  rw [← hvelocity]
  exact map_heisenbergEvolution_symmetrizedProduct
    (boundedOneBodyOperator (Site := SpinfulSite Grid)).toLinearMap hbar (finiteRashbaMomentumHamiltonian params momentum) position
    (spinOneBodyLinear spinScale component)

/-- The physical spin-displacement derivative, supplied at the same momentum
grid as the conventional Rashba spin/charge channel, is a candidate measured
proper current. Its source and contact observable are inherited unchanged from
the existing channel; no separate Kubo infrastructure is introduced.

The supplied `position` is not derived from the finite momentum labels. -/
noncomputable def finiteRashbaMomentumSpinDisplacementResponseChannel
    [LinearOrder Grid]
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (hbar spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (measured source : Fin 2) (charge : ℂ)
    (position : (SpinfulSite Grid →₀ ℂ) →ₗ[ℂ] (SpinfulSite Grid →₀ ℂ))
    (contact :
      FiniteLatticeHilbertFock (SpinfulSite Grid) →L[ℂ]
        FiniteLatticeHilbertFock (SpinfulSite Grid)) :
    QuantumTheory.LinearResponse.ResponseChannel
      (FiniteLatticeHilbertFock (SpinfulSite Grid)) :=
  { finiteRashbaMomentumSpinChargeChannel params momentum spinScale component
        measured source charge contact with
    measured :=
      boundedOneBodyOperator
        (properCurrent hbar
          (finiteRashbaMomentumHamiltonian params momentum)
          position (spinOneBodyLinear spinScale component)) }

/-- At finite momentum-grid/Fock cutoff, under the explicitly assumed
`δ_H X_i = v_i` identity, the *retarded* spin-displacement/charge kernel
is the conventional spin/charge kernel plus the torque-dipole/charge kernel.
This is a model-level consequence of the already-proved Fock observable
decomposition and the existing measured-observable linearity of Kubo response.

Contact terms are separate: this identity concerns the retarded kernel, not
a full electric-field conductivity or the source-dependent observable variation.
No finite-grid position operator or local torque-divergence law is asserted. -/
theorem finiteRashbaMomentumSpinDisplacement_retardedKernel_eq_conventional_add_torque
    [LinearOrder Grid]
    (params : HamiltonianParameters) (momentum : Grid → ℝ × ℝ)
    (hbar : ℝ) (hhbar : 0 < hbar)
    (spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (measured source : Fin 2) (charge : ℂ)
    (position : (SpinfulSite Grid →₀ ℂ) →ₗ[ℂ] (SpinfulSite Grid →₀ ℂ))
    (hvelocity :
      heisenbergEvolution hbar
        (finiteRashbaMomentumHamiltonian params momentum) position =
      finiteRashbaMomentumVelocity params momentum measured)
    (contact :
      FiniteLatticeHilbertFock (SpinfulSite Grid) →L[ℂ]
        FiniteLatticeHilbertFock (SpinfulSite Grid))
    (expectation :
      QuantumTheory.LinearResponse.NormalizedExpectation
        (FiniteLatticeHilbertFock (SpinfulSite Grid)))
    (t s : ℝ) :
    (finiteRashbaMomentumSpinDisplacementResponseChannel
        params momentum hbar spinScale component measured source charge position contact).retardedKernel
        (QuantumTheory.LinearResponse.freePropagatorGroup
          (finiteRashbaMomentumFreeSystem params momentum hbar hhbar))
        hbar expectation t s =
      (finiteRashbaMomentumSpinChargeChannel
          params momentum spinScale component measured source charge contact).retardedKernel
          (QuantumTheory.LinearResponse.freePropagatorGroup
            (finiteRashbaMomentumFreeSystem params momentum hbar hhbar))
          hbar expectation t s +
      QuantumTheory.LinearResponse.retardedSusceptibility
        (QuantumTheory.LinearResponse.freePropagatorGroup
          (finiteRashbaMomentumFreeSystem params momentum hbar hhbar))
        hbar expectation
        (boundedOneBodyOperator
          (LinearMap.symmetrizedProduct (K := ℂ) position
            (heisenbergEvolution hbar
              (finiteRashbaMomentumHamiltonian params momentum)
              (spinOneBodyLinear spinScale component))))
        (boundedOneBodyOperator
          (charge • finiteRashbaMomentumVelocity params momentum source))
        t s := by
  let U := QuantumTheory.LinearResponse.freePropagatorGroup
    (finiteRashbaMomentumFreeSystem params momentum hbar hhbar)
  let B := boundedOneBodyOperator
    (charge • finiteRashbaMomentumVelocity params momentum source)
  let J := SecondQuantization.Fermionic.Transport.boundedSpinCurrentLinear
    (finiteRashbaMomentumVelocity params momentum measured) spinScale component
  let T := boundedOneBodyOperator
    (LinearMap.symmetrizedProduct (K := ℂ) position
      (heisenbergEvolution hbar
        (finiteRashbaMomentumHamiltonian params momentum)
        (spinOneBodyLinear spinScale component)))
  change QuantumTheory.LinearResponse.retardedSusceptibility U hbar expectation
      (boundedOneBodyOperator
        (properCurrent hbar
          (finiteRashbaMomentumHamiltonian params momentum)
          position (spinOneBodyLinear spinScale component)))
      B t s =
    QuantumTheory.LinearResponse.retardedSusceptibility U hbar expectation J B t s +
      QuantumTheory.LinearResponse.retardedSusceptibility U hbar expectation T B t s
  rw [finiteRashbaMomentumSpinDisplacement_fock_decomposition
    params momentum hbar spinScale component measured position hvelocity]
  exact (QuantumTheory.LinearResponse.retardedSusceptibilityMeasuredLinearMap
    U hbar expectation B t s).map_add J T

/-! ## Real-space proper-current bridge -/

/-- On an arbitrary finite planar Rashba lattice, the spin-displacement
derivative is the conventional spin current plus torque dipole, with position
and velocity supplied by the same physical geometry and hopping Hamiltonian.
No momentum-derivative/position compatibility hypothesis is required.
This is a global operator identity, not a local source-free continuity law. -/
theorem realSpaceRashbaSpinDisplacement_fock_decomposition
    {Site : Type*} [LinearOrder Site] [Fintype Site]
    (geometry : LatticeGeometry Site (ℝ × ℝ))
    (bond : Site → Site → Option (ℝ × ℝ))
    (onsite exchange : Site → ℝ)
    (direction : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hbar spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace) :
    let H := (realSpaceRashbaHopping geometry bond onsite exchange).operator
    let X := (spinfulGeometry geometry).directionalPosition direction
    let S := spinOneBodyLinear (Site := Site) spinScale component
    boundedOneBodyOperator
        (properCurrent hbar H X S) =
      SecondQuantization.Fermionic.Transport.boundedSpinCurrentLinear
          (heisenbergEvolution hbar H X) spinScale component +
        boundedOneBodyOperator
          (LinearMap.symmetrizedProduct (K := ℂ) X
            (heisenbergEvolution hbar H S)) := by
  exact map_heisenbergEvolution_symmetrizedProduct
    (boundedOneBodyOperator (Site := SpinfulSite Site)).toLinearMap hbar (realSpaceRashbaHopping geometry bond onsite exchange).operator
    ((spinfulGeometry geometry).directionalPosition direction)
    (spinOneBodyLinear spinScale component)


end
end QuantumTheory.Models.RashbaExchange
