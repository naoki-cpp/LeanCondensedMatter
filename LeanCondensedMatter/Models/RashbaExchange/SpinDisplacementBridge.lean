import LeanCondensedMatter.Models.RashbaExchange.FiniteMomentumSpinResponse
import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.ConductivityNormalization
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table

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

/-- Free dynamics for the same finite real-space Rashba Hamiltonian used in
the displacement and Peierls source. Hermiticity is proved by the hopping
construction, not assumed independently. -/
noncomputable def realSpaceRashbaFreeSystem
    {Site : Type*} [LinearOrder Site] [Fintype Site]
    (geometry : LatticeGeometry Site (ℝ × ℝ))
    (bond : Site → Site → Option (ℝ × ℝ))
    (onsite exchange : Site → ℝ)
    (hbar : ℝ) (hhbar : 0 < hbar) :
    QuantumTheory.LinearResponse.BoundedFreeSystem
      (FiniteLatticeHilbertFock (SpinfulSite Site)) where
  hamiltonian := ⟨boundedHoppingHamiltonian (realSpaceRashbaHopping geometry bond onsite exchange),
    realSpaceRashbaHamiltonian_isSelfAdjoint geometry bond onsite exchange⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The real-space Rashba proper-current/charge channel uses the generic
finite-lattice spin-displacement response with the actual Rashba hopping.
Set `sourceValue = f t` for a causal response to profile `f` at time `t`,
or `sourceValue = 1` for source-normalized frequency/Lehmann response.
Use `realSpaceRashbaFreeSystem` with the same hopping inputs and hbar. -/
noncomputable def realSpaceRashbaSpinDisplacementResponseChannel
    {Site : Type*} [LinearOrder Site] [Fintype Site]
    (geometry : LatticeGeometry Site (ℝ × ℝ))
    (bond : Site → Site → Option (ℝ × ℝ))
    (onsite exchange : Site → ℝ)
    (measured source : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hbar q spinScale : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (sourceValue : ℝ) :
    QuantumTheory.LinearResponse.ResponseChannel
      (FiniteLatticeHilbertFock (SpinfulSite Site)) :=
  SecondQuantization.Fermionic.Transport.boundedProperCurrentDirectionalResponseChannel
    (spinfulGeometry geometry) measured source (realSpaceRashbaHopping geometry bond onsite exchange)
    hbar q (spinOneBodyLinear spinScale component) sourceValue

/-! ## Single-electron spectral reduction in real space -/

open QuantumTheory.LinearResponse
open SecondQuantization.Fermionic.Transport

/-- The actual finite real-space hopping Hamiltonian in the one-particle
Hilbert space. Self-adjointness follows by restricting the already proved
self-adjoint Fock Hamiltonian to its invariant degree-one subspace. -/
noncomputable def realSpaceRashbaOneParticleFreeSystem
    {Site : Type*} [LinearOrder Site] [Fintype Site]
    (geometry : LatticeGeometry Site (ℝ × ℝ))
    (bond : Site → Site → Option (ℝ × ℝ))
    (onsite exchange : Site → ℝ) (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (EuclideanSpace ℂ (SpinfulSite Site)) where
  hamiltonian := ⟨SecondQuantization.Common.finiteHilbertOperatorAlgEquiv
    (realSpaceRashbaHopping geometry bond onsite exchange).operator, by
    let K := realSpaceRashbaHopping geometry bond onsite exchange
    let A := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv K.operator
    change IsSelfAdjoint A
    have hA : IsSelfAdjoint (finiteSecondQuantization A) := by
      rw [show finiteSecondQuantization A = boundedHoppingHamiltonian K from
        finiteSecondQuantization_ofAlgebraic K.operator]
      exact realSpaceRashbaHamiltonian_isSelfAdjoint geometry bond onsite exchange
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    let j := SecondQuantization.Fermionic.AlgebraicFock.finiteHilbertOneParticleEmbedding
      (SecondQuantization.Common.finiteHilbertOrthonormalBasis (Config := SpinfulSite Site))
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA) (j x) (j y)
    change inner ℂ (finiteSecondQuantization A (j x)) (j y) =
      inner ℂ (j x) (finiteSecondQuantization A (j y)) at h
    change inner ℂ (A x) y = inner ℂ x (A y)
    simpa only [j, finiteSecondQuantization_apply_oneParticle,
      LinearIsometry.inner_map_map] using h⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The proper spin conductivity of a selected one-electron energy
eigenstate of the real-space Rashba lattice is evaluated by the existing
finite Lehmann table on the one-particle Hilbert space. Both vertices are
the actual displacement and geometric Peierls source; the Fock state,
stationarity, and energy eigenbasis are constructed, not supplied as
hypotheses. No nondegeneracy, ground-state choice, or nonvanishing is assumed. -/
theorem realSpaceRashbaSpinDisplacement_oneElectron_conductivity_eq_finiteLehmannTable
    {Site : Type*} [LinearOrder Site] [Fintype Site]
    (volume : QuantumTheory.Transport.PositiveVolume)
    (geometry : LatticeGeometry Site (ℝ × ℝ))
    (bond : Site → Site → Option (ℝ × ℝ))
    (onsite exchange : Site → ℝ)
    (measured source : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hbar q spinScale : ℝ) (hhbar : 0 < hbar)
    (component : QuantumTheory.SpinHalf.SpinSpace)
    (occupied : Fin (Module.finrank ℂ (EuclideanSpace ℂ (SpinfulSite Site))))
    (ω η : ℝ) (hη : 0 < η) :
    let one := realSpaceRashbaOneParticleFreeSystem geometry bond onsite exchange hbar hhbar
    let many := realSpaceRashbaFreeSystem geometry bond onsite exchange hbar hhbar
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied one occupied
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ (SpinfulSite Site)) 1) :=
      ⟨data.basis occupied, by simpa using data.basis.orthonormal.1 occupied⟩
    let channel := realSpaceRashbaSpinDisplacementResponseChannel
      geometry bond onsite exchange measured source hbar q spinScale component 1
    let K := realSpaceRashbaHopping geometry bond onsite exchange
    let D := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv
      (LinearMap.symmetrizedProduct (K := ℂ)
        ((spinfulGeometry geometry).directionalPosition measured)
        (spinOneBodyLinear (Site := Site) spinScale component))
    let B := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv
      (QuantumTheory.PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ) •
        ⁅K.operator, (spinfulGeometry geometry).directionalPosition source⁆)
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) hbar
        (QuantumTheory.pure (oneParticleFockState ψ)).toNormalizedExpectation ω η) =
      -finiteLehmannTableResponse hbar ω η (finiteLehmannTableOfEigenbasis one data D B) /
        (volume.volume : ℂ) := by
  let one := realSpaceRashbaOneParticleFreeSystem geometry bond onsite exchange hbar hhbar
  let many := realSpaceRashbaFreeSystem geometry bond onsite exchange hbar hhbar
  let data := EnergyEigenbasisLehmannData.ofSingleOccupied one occupied
  let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ (SpinfulSite Site)) 1) :=
    ⟨data.basis occupied, by simpa using data.basis.orthonormal.1 occupied⟩
  let channel := realSpaceRashbaSpinDisplacementResponseChannel
    geometry bond onsite exchange measured source hbar q spinScale component 1
  let K := realSpaceRashbaHopping geometry bond onsite exchange
  let D₀ := LinearMap.symmetrizedProduct (K := ℂ)
    ((spinfulGeometry geometry).directionalPosition measured)
    (spinOneBodyLinear (Site := Site) spinScale component)
  let B₀ := QuantumTheory.PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ) •
    ⁅K.operator, (spinfulGeometry geometry).directionalPosition source⁆
  let D := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv D₀
  let B := SecondQuantization.Common.finiteHilbertOperatorAlgEquiv B₀
  let ρ := (QuantumTheory.pure (oneParticleFockState ψ)).toNormalizedExpectation
  have hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1 :=
    (finiteSecondQuantization_ofAlgebraic K.operator).symm
  have hbarEq : many.hbar = one.hbar := rfl
  have hstationary : IsStationary (freePropagatorGroup many) ρ :=
    isStationary_oneParticleFockState one many hH ψ (data.energy occupied)
      (data.hamiltonian_apply_basis occupied)
  have hD : boundedOneBodyOperator D₀ = finiteSecondQuantization D :=
    (finiteSecondQuantization_ofAlgebraic D₀).symm
  have hB : channel.source = finiteSecondQuantization B := by
    change boundedDirectionalCurrent (spinfulGeometry geometry) source
      (hbar : ℂ) (q : ℂ) K = finiteSecondQuantization B
    rw [boundedDirectionalCurrent_eq_positionCommutator]
    exact ((finiteSecondQuantization_ofAlgebraic B₀).trans
      (map_smul (boundedOneBodyOperator (Site := SpinfulSite Site)) _ _)).symm
  have hoccupied : data.probability occupied = 1 := by
    simp [data, EnergyEigenbasisLehmannData.ofSingleOccupied]
  change QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) hbar ρ ω η) =
    -finiteLehmannTableResponse hbar ω η (finiteLehmannTableOfEigenbasis one data D B) /
      (volume.volume : ℂ)
  have hconductivity := boundedProperCurrentDirectionalResponseChannel_conductivity_eq
    volume many (spinfulGeometry geometry) measured source K q
    (spinOneBodyLinear (Site := Site) spinScale component) (by rfl) ρ hstationary ω η hη
  change QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) hbar ρ ω η) =
      -adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
        ρ (boundedOneBodyOperator D₀) channel.source ω η / (volume.volume : ℂ) at hconductivity
  rw [hconductivity]
  change -adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
      ρ (boundedOneBodyOperator D₀) channel.source ω η / (volume.volume : ℂ) = _
  rw [hD, hB]
  have hresponse :=
    adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable
      one many hH hbarEq data occupied hoccupied D B ω η hη
  exact congrArg (fun z : ℂ => -z / (volume.volume : ℂ)) hresponse

end
end QuantumTheory.Models.RashbaExchange
