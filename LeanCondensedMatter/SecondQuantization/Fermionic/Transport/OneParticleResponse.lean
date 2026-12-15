import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.Transport.FiniteConductivityTable.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility

set_option linter.style.header false

/-! # One-electron Kubo response in the full finite Fock space

A normalized eigenvector of the one-body Hamiltonian defines a physical
rank-one stationary state of the second-quantized Hamiltonian. The
one-particle restriction of bounded second quantization and its Lie
homomorphism property identify the full-Fock causal kernel with the
one-particle kernel. For a supplied finite energy eigenbasis with one
occupied level, the existing Lehmann table evaluates this response.
No diagonalization or thermodynamic limit is assumed.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse
open _root_.SecondQuantization.Fermionic.Lattice
open _root_.SecondQuantization.Fermionic.AlgebraicFock (finiteSecondQuantization
  finiteSecondQuantization_ofAlgebraic finiteSecondQuantization_lie
  finiteSecondQuantization_apply_oneParticle inner_finiteSecondQuantization_oneParticle
  finiteSecondQuantization_exp_conjugate)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Site : Type*} [LinearOrder Site] [Fintype Site]

/-- Free dynamics of a self-adjoint finite hopping Hamiltonian in Fock space. -/
noncomputable def finiteHoppingFreeSystem
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (hK : IsSelfAdjoint (boundedHoppingHamiltonian K))
    (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)) where
  hamiltonian := ⟨boundedHoppingHamiltonian K, hK⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The one-particle realization of the same finite hopping Hamiltonian.
Self-adjointness follows by restricting the Fock Hamiltonian to degree one. -/
noncomputable def finiteHoppingOneParticleFreeSystem
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (hK : IsSelfAdjoint (boundedHoppingHamiltonian K))
    (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (EuclideanSpace ℂ Site) where
  hamiltonian := ⟨Common.finiteHilbertOperatorAlgEquiv K, by
    let A := Common.finiteHilbertOperatorAlgEquiv K
    change IsSelfAdjoint A
    have hA : IsSelfAdjoint (finiteSecondQuantization A) := by
      rw [show finiteSecondQuantization A = boundedHoppingHamiltonian K from
        finiteSecondQuantization_ofAlgebraic K]
      exact hK
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    let j := AlgebraicFock.finiteHilbertOneParticleEmbedding
      (Common.finiteHilbertOrthonormalBasis (Config := Site))
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA) (j x) (j y)
    change inner ℂ (finiteSecondQuantization A (j x)) (j y) =
      inner ℂ (j x) (finiteSecondQuantization A (j y)) at h
    change inner ℂ (A x) y = inner ℂ x (A y)
    simpa only [j, finiteSecondQuantization_apply_oneParticle,
      LinearIsometry.inner_map_map] using h⟩
  hbar := hbar
  hbar_pos := hhbar

/-- The physical one-electron state in the actual finite lattice Fock space. -/
def oneParticleFockState (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1)) :
    ↥(Metric.sphere (0 : Common.FiniteHilbertFock (Occupation Site)) 1) :=
  ⟨AlgebraicFock.finiteHilbertOneParticleEmbedding
      (Common.finiteHilbertOrthonormalBasis (Config := Site)) ψ.1,
    by simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometry.norm_map] using
       norm_eq_of_mem_sphere ψ⟩

/-- A one-body energy eigenvector lifts to a stationary pure Fock state. -/
theorem isStationary_oneParticleFockState
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1)) (energy : ℝ)
    (hψ : one.hamiltonian.1 ψ.1 = (energy : ℂ) • ψ.1) :
    IsStationary (freePropagatorGroup many)
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
        (oneParticleFockState (Site := Site) ψ)).toNormalizedFunctional := by
  apply isStationary_pure_of_eigenvector many _ energy
  let j := AlgebraicFock.finiteHilbertOneParticleEmbedding
    (Common.finiteHilbertOrthonormalBasis (Config := Site))
  change many.hamiltonian.1 (j ψ.1) = (energy : ℂ) • j ψ.1
  rw [hH, finiteSecondQuantization_apply_oneParticle, hψ, map_smul]

/-- Bounded Heisenberg evolution of a second-quantized one-body observable
is the second quantization of the original one-body evolution. -/
theorem finiteSecondQuantization_heisenbergEvolution
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (A : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site) (t : ℝ) :
    finiteSecondQuantization (heisenbergEvolution (freePropagatorGroup one) t A) =
      heisenbergEvolution (freePropagatorGroup many) t (finiteSecondQuantization A) := by
  have hgen : schrodingerGenerator many =
      finiteSecondQuantization (schrodingerGenerator one) := by
    simp only [schrodingerGenerator, hhbar, hH, map_smul]
  simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp, hgen]
  have hone (s : ℝ) : (s : ℂ) • schrodingerGenerator one =
      s • schrodingerGenerator one :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s (schrodingerGenerator one)).symm
  have hmany (s : ℝ) :
      (s : ℂ) • finiteSecondQuantization (schrodingerGenerator one) =
        s • finiteSecondQuantization (schrodingerGenerator one) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) s
      (finiteSecondQuantization (schrodingerGenerator one))).symm
  rw [hone (-t), hone t, hmany (-t), hmany t]
  simpa only [neg_smul, neg_neg] using
    finiteSecondQuantization_exp_conjugate (b := Common.finiteHilbertOrthonormalBasis (Config := Site))
      (schrodingerGenerator one) A (-t)

/-- The full-Fock susceptibility of any normalized one-particle state
equals the original one-particle susceptibility. This is a pointwise
kernel identity and hence a transform identity, without an eigenbasis,
stationarity, or a positive-rate assumption on the totalized integral. -/
theorem adiabaticFrequencyDomainSusceptibility_oneParticleFock
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1))
    (A B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site)
    (ω η : ℝ) :
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
      (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
        (oneParticleFockState (Site := Site) ψ)).toNormalizedFunctional
      (finiteSecondQuantization A) (finiteSecondQuantization B) ω η =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup one) one.hbar
        (QuantumTheory.pure (H := EuclideanSpace ℂ Site) ψ).toNormalizedFunctional A B ω η := by
  let ψmany := oneParticleFockState (Site := Site) ψ
  let ρmany : NormalizedFunctional (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) :=
    (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site)) ψmany).toNormalizedFunctional
  let ρone : NormalizedFunctional (EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site) :=
    (QuantumTheory.pure (H := EuclideanSpace ℂ Site) ψ).toNormalizedFunctional
  change adiabaticFrequencyDomainSusceptibility (freePropagatorGroup many) many.hbar
    ρmany (finiteSecondQuantization (Mode := Site) A) (finiteSecondQuantization (Mode := Site) B) ω η =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup one) one.hbar ρone A B ω η
  have hexpect (C : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site) :
      ρmany (finiteSecondQuantization (Mode := Site) C) = ρone C := by
    change (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site)) ψmany).expectation
        (finiteSecondQuantization (Mode := Site) C) =
      (QuantumTheory.pure (H := EuclideanSpace ℂ Site) ψ).expectation C
    rw [DensityOperator.expectation_pure ψmany, DensityOperator.expectation_pure ψ]
    exact inner_finiteSecondQuantization_oneParticle (b := Common.finiteHilbertOrthonormalBasis (Config := Site)) C ψ.1 ψ.1
  have hkernel (t : ℝ) :
      retardedSusceptibility (freePropagatorGroup many) many.hbar
        ρmany (finiteSecondQuantization (Mode := Site) A) (finiteSecondQuantization (Mode := Site) B) t 0 =
      retardedSusceptibility (freePropagatorGroup one) one.hbar ρone A B t 0 := by
    simp only [retardedSusceptibility,
      commutatorSusceptibility, heisenbergEvolution_zero, hhbar]
    rw [← finiteSecondQuantization_heisenbergEvolution (Site := Site) one many hH hhbar A t,
      ← finiteSecondQuantization_lie (b := Common.finiteHilbertOrthonormalBasis (Config := Site))]
    rw [hexpect]
  unfold adiabaticFrequencyDomainSusceptibility adiabaticFrequencySusceptibilityIntegrand
  simp_rw [hkernel]

/-- The full-Fock fixed-rate mixed susceptibility of a single-electron
state is the existing finite one-particle Lehmann table, for a supplied
energy eigenbasis with exactly one occupied level. The state on the
full Fock space is the normalized embedded eigenvector, not a separate
one-particle probability ansatz on the many-body space. -/
theorem adiabaticFrequencyDomainSusceptibility_oneParticleFock_eq_finiteLehmannTable
    {ι : Type*} [Fintype ι]
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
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
        (oneParticleFockState (Site := Site) ψ)).toNormalizedFunctional
      (finiteSecondQuantization A) (finiteSecondQuantization B) ω η =
      finiteLehmannTableResponse one.hbar ω η (finiteLehmannTableOfEigenbasis one data A B) := by
  intro ψ
  rw [adiabaticFrequencyDomainSusceptibility_oneParticleFock one many hH hhbar,
    ← eigenbasisNormalizedFunctional_eq_pure_of_single one data occupied hoccupied,
    finiteLehmannTableResponse_ofEigenbasis]
  exact adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
    one data A B ω η hη

/-- For any one-body displacement and source, the stationary physical
one-electron Fock conductivity is evaluated by the one-particle Lehmann
table. The many-body Hamiltonian is the second quantization of the one-body
Hamiltonian, with the same hbar; no lattice geometry or Peierls source is required. -/
theorem displacementConductivity_oneParticleFock_eq_finiteLehmannTable
    {ι : Type*} [Fintype ι]
    (volume : QuantumTheory.Transport.PositiveVolume)
    (one : BoundedFreeSystem (EuclideanSpace ℂ Site))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Site)))
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (data : EnergyEigenbasisLehmannData one ι) (occupied : ι)
    (hoccupied : data.probability occupied = 1)
    (D B : EuclideanSpace ℂ Site →L[ℂ] EuclideanSpace ℂ Site)
    (ω η : ℝ) (hη : 0 < η) :
    let ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ Site) 1) :=
      ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
        data.basis.orthonormal.1 occupied⟩
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      (ResponseChannel.infiniteTimeAdiabaticResponse
        (ResponseChannel.ofDisplacement many.hbar many.hamiltonian.1
          (finiteSecondQuantization D) (finiteSecondQuantization B) 1)
        (freePropagatorGroup many) many.hbar
        (QuantumTheory.pure (H := Common.FiniteHilbertFock (Occupation Site))
          (oneParticleFockState (Site := Site) ψ)).toNormalizedFunctional ω η) =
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
