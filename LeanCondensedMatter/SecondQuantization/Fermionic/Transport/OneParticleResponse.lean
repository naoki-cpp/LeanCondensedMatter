import LeanCondensedMatter.QuantumTheory.Dynamics.EquationsOfMotion
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.Transport.FiniteConductivityTable.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-! # One-electron Kubo response in the full finite Fock space

The Hamiltonian need only act as the prescribed one-body Hamiltonian on
the embedded one-electron sector. The measured and source operators are
one-body lifts and preserve this sector. Their two-time commutator uses
the measured-first convention of [Panhans–Ortmann, Eq. (3)](https://arxiv.org/pdf/2104.08608#page=2).
A normalized energy eigenvector gives a stationary state for the
contact-inclusive displacement response.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse
open _root_.SecondQuantization.Fermionic.AlgebraicFock
  (finiteHilbertOneParticleEmbedding finiteSecondQuantization finiteSecondQuantization_apply_oneParticle)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Site : Type*} [LinearOrder Site] [Fintype Site]

local notation "j₁" => (finiteHilbertOneParticleEmbedding (EuclideanSpace.basisFun Site ℂ))

/-- Free dynamics of a self-adjoint finite hopping Hamiltonian in Fock space. -/
noncomputable def finiteHoppingFreeSystem
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (hK : IsSelfAdjoint (boundedOneBodyOperator K))
    (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)) where
  hamiltonian := ⟨boundedOneBodyOperator K, hK⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The one-particle realization of the same finite hopping Hamiltonian.
Self-adjointness follows by restricting the Fock Hamiltonian to degree one. -/
noncomputable def finiteHoppingOneParticleFreeSystem
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (hK : IsSelfAdjoint (boundedOneBodyOperator K))
    (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (EuclideanSpace ℂ Site) where
  hamiltonian := ⟨Common.finiteHilbertOperatorAlgEquiv K, by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK) (j₁ x) (j₁ y)
    simpa only [ContinuousLinearMap.coe_coe, boundedOneBodyOperator_apply_oneParticle,
      LinearIsometry.inner_map_map] using h⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The physical one-electron state in the actual finite lattice Fock space. -/
def oneParticleFockState (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1)) :
    ↥(Metric.sphere (0 : Common.FiniteHilbertFock (Occupation Site)) 1) :=
  ⟨j₁ ψ.1,
    by simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometry.norm_map] using
       norm_eq_of_mem_sphere ψ⟩

/-- A one-body energy eigenvector lifts to a stationary pure Fock state. -/
theorem isStationary_oneParticleFockState
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : ∀ v, many.hamiltonian.1 (j₁ v) = j₁ (one.hamiltonian.1 v))
    (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1)) (energy : ℝ)
    (hψ : one.hamiltonian.1 ψ.1 = (energy : ℂ) • ψ.1) :
    IsStationary (freePropagatorGroup many)
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
        (oneParticleFockState (Site := Site) ψ)).expectation := by
  apply isStationary_pure_of_eigenvector many _ energy
  change many.hamiltonian.1 (j₁ ψ.1) = (energy : ℂ) • j₁ ψ.1
  rw [hH, hψ, map_smul]

/-- The two-time commutator kernel restricts to the one-electron sector.
This holds for any normalized initial vector, not only an energy eigenvector. -/
theorem commutatorSusceptibility_oneParticleFock
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : ∀ v, many.hamiltonian.1 (j₁ v) = j₁ (one.hamiltonian.1 v))
    (hhbar : many.hbar = one.hbar) (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1))
    (A B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site) (t s : ℝ) :
    commutatorSusceptibility (freePropagatorGroup many) many.hbar
      (QuantumTheory.pure (oneParticleFockState ψ)).expectation
      (finiteSecondQuantization A) (finiteSecondQuantization B) t s =
    commutatorSusceptibility (freePropagatorGroup one) one.hbar (QuantumTheory.pure ψ).expectation A B t s := by
  have hU (r : ℝ) (v : EuclideanSpace ℂ Site) :
      freePropagator many r (j₁ v) = j₁ (freePropagator one r v) :=
    freePropagator_apply_intertwine one many (j₁).toContinuousLinearMap hH hhbar r v
  simp only [commutatorSusceptibility, hhbar, DensityOperator.expectation_pure,
    oneParticleFockState, LieRing.of_associative_ring_bracket, sub_apply,
    heisenbergEvolution_freePropagatorGroup_apply, mul_apply_eq_comp, hU,
    finiteSecondQuantization, finiteSecondQuantization_apply_oneParticle]
  rw [← map_sub, LinearIsometry.inner_map_map]

/-- The full-Fock susceptibility of any normalized one-particle state
equals the original one-particle susceptibility at a positive switching rate.
The pointwise kernel identity requires neither stationarity nor an eigenbasis. -/
theorem adiabaticFrequencyDomainSusceptibility_oneParticleFock
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : ∀ v, many.hamiltonian.1 (j₁ v) = j₁ (one.hamiltonian.1 v))
    (hhbar : many.hbar = one.hbar)
    (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1))
    (A B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site)
    (ω η : ℝ) (hη : 0 < η) :
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
        (oneParticleFockState (Site := Site) ψ)).expectation
      (finiteSecondQuantization A) (finiteSecondQuantization B) ω η
      (adiabaticIntegrable_of_bounded_pos many _ _ _ _ _ hη).integrable =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup one) one.hbar
        (QuantumTheory.pure (H := EuclideanSpace ℂ Site) ψ).expectation A B ω η
        (adiabaticIntegrable_of_bounded_pos one _ _ _ _ _ hη).integrable := by
  have hm := (adiabaticIntegrable_of_bounded_pos many
    (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
      (oneParticleFockState (Site := Site) ψ)).expectation
    (finiteSecondQuantization A) (finiteSecondQuantization B) ω η hη).integrable
  have ho := (adiabaticIntegrable_of_bounded_pos one
    (QuantumTheory.pure (H := EuclideanSpace ℂ Site) ψ).expectation A B ω η hη).integrable
  unfold adiabaticFrequencyDomainSusceptibility
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [adiabaticFrequencySusceptibilityIntegrand, retardedSusceptibility,
    commutatorSusceptibility_oneParticleFock one many hH hhbar ψ A B]

/-- The full-Fock fixed-rate mixed susceptibility of a single-electron
state is the existing finite one-particle Lehmann table, for a supplied
energy eigenbasis with exactly one occupied level. The state on the
full Fock space is the normalized embedded eigenvector, not a separate
one-particle probability ansatz on the many-body space. -/
theorem adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable
    {ι : Type*} [Fintype ι]
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : ∀ v, many.hamiltonian.1 (j₁ v) = j₁ (one.hamiltonian.1 v))
    (hhbar : many.hbar = one.hbar)
    (data : EnergyEigenbasisLehmannData one ι) (occupied : ι)
    (hoccupied : data.probability occupied = 1)
    (A B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site)
    (ω η : ℝ) (hη : 0 < η) :
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
        (oneParticleFockState (Site := Site) ψ)).expectation
      (finiteSecondQuantization A) (finiteSecondQuantization B) ω η
      (adiabaticIntegrable_of_bounded_pos many _ _ _ _ _ hη).integrable =
      finiteLehmannTableResponse one.hbar ω η (finiteLehmannTableOfEigenbasis one data A B) := by
  intro ψ
  have hρ : eigenbasisDensityOperator one data = QuantumTheory.pure ψ := by
    apply QuantumTheory.DensityOperator.eq_pure_of_apply_eq_self
    simp only [ψ, eigenbasisDensityOperator_apply_basis, hoccupied, Complex.ofReal_one, one_smul]
  rw [adiabaticFrequencyDomainSusceptibility_oneParticleFock one many hH hhbar ψ A B ω η hη,
    ← hρ,
    finiteLehmannTableResponse_ofEigenbasis]
  exact adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
    one data A B ω η hη

/-- For any one-body displacement and source, the stationary physical
one-electron Fock conductivity is evaluated by the one-particle Lehmann
table. The two dynamics agree on the one-electron sector at the same ℏ. -/
theorem displacementConductivity_oneParticleFock_eq_finiteLehmannTable
    {ι : Type*} [Fintype ι]
    (volume : QuantumTheory.Transport.PositiveVolume)
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : ∀ v, many.hamiltonian.1 (j₁ v) = j₁ (one.hamiltonian.1 v))
    (hhbar : many.hbar = one.hbar)
    (data : EnergyEigenbasisLehmannData one ι) (occupied : ι)
    (hoccupied : data.probability occupied = 1)
    (D B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site)
    (ω η : ℝ) (hη : 0 < η) :
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
      (ResponseChannel.infiniteTimeAdiabaticResponse
        (ResponseChannel.ofDisplacement many.hbar many.hamiltonian.1
          (finiteSecondQuantization D) (finiteSecondQuantization B) 1)
        (freePropagatorGroup many) many.hbar
        (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
          (oneParticleFockState (Site := Site) ψ)).expectation ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag) =
      -finiteLehmannTableResponse one.hbar ω η (finiteLehmannTableOfEigenbasis one data D B) /
        (volume.volume : ℂ) := by
  intro ψ
  rw [QuantumTheory.Transport.displacementConductivity_eq volume many _
    (isStationary_oneParticleFockState one many hH ψ (data.energy occupied)
      (data.hamiltonian_apply_basis occupied)) _ _ ω η hη]
  exact congrArg (fun z : ℂ => -z / (volume.volume : ℂ))
    (adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable
      one many hH hhbar data occupied hoccupied D B ω η hη)

end
end SecondQuantization.Fermionic.Transport
