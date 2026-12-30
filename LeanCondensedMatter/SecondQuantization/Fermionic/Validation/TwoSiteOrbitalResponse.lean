import LeanCondensedMatter.Models.OrbitalTransport.TwoSite
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Symmetry
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.DensityOperator.Finite
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Bounded fermionic Kubo response for the two-site internal-orbital model

The four one-particle basis labels are (0,p_x), (0,p_y), (1,p_x), (1,p_y).
The existing matrix-to-Hilbert-space representation is lifted by
`finiteSecondQuantization` on the full 16-dimensional fermionic Fock space.

The Hamiltonian is the second quantization of the explicit two-site orbital
Hamiltonian, rather than an unrelated free propagator. A measured orbital bond
flux is paired with a charge bond-current source derived from the *same*
hopping Hamiltonian. The fixed-observable Kubo channel is a specific response
convention: it does not include the explicit Peierls derivative of a source-
dependent orbital current, and the response to vector potential must not be
called a physical DC orbital Hall conductivity without further contact, field
and geometry normalizations.
-/

namespace SecondQuantization.Fermionic.Validation.TwoSiteOrbitalResponse

open _root_.SecondQuantization.Fermionic.AlgebraicFock
open QuantumTheory.LinearResponse
open QuantumTheory.Models.OrbitalTransport.TwoSite

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- Full finite fermionic Fock space for four spinless orbital modes. -/
abbrev OrbitalFock := Common.FiniteHilbertFock (Occupation (Fin 4))

/-- Canonical finite free dynamics of the same orbital Hamiltonian with ℏ=1. -/
noncomputable def orbitalFreeSystem (Δ hoppingStrength : ℝ) :
    BoundedFreeSystem OrbitalFock := by
  let A := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ hoppingStrength)
  have hA : IsSelfAdjoint A := by
    apply IsSelfAdjoint.map (Matrix.toEuclideanCLM :
      OrbitalMatrix ≃⋆ₐ[ℂ] (OneParticleSpace →L[ℂ] OneParticleSpace))
    exact (hamiltonian_isHermitian Δ hoppingStrength).isSelfAdjoint
  have hstar : star (finiteSecondQuantization A) = finiteSecondQuantization (star A) :=
    star_finiteHilbertOperator_dGamma (EuclideanSpace.basisFun (Fin 4) ℂ) A
  exact ⟨⟨finiteSecondQuantization A, by rw [isSelfAdjoint_iff, hstar, hA.star_eq]⟩, 1, by norm_num⟩

/-- A concrete mixed orbital-flux / charge-source causal response channel.
Its fixed measured observable has no explicit source/contact variation by
construction; a Peierls-dependent measured orbital flux requires another channel. -/
noncomputable def orbitalChargeResponseChannel (hoppingStrength : ℝ) :
    ResponseChannel OrbitalFock :=
  ResponseChannel.fixed
    (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux hoppingStrength 0)))
    (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (chargeBondSource hoppingStrength)))

/-- The bounded mixed response channel uses the same projected bond in both
slots, transporting the internal moment in the measured slot and unit charge
in the source slot. This identifies the concrete channel, not a new response. -/
theorem orbitalChargeResponseChannel_eq_bondTransport (t : ℝ) :
    orbitalChargeResponseChannel t = ResponseChannel.fixed
      (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
        (QuantumTheory.ConservationLaw.bondTransport (QuantumTheory.ConservationLaw.heisenbergScale 1)
          (hopping t) (localOrbitalMoment 0 + localOrbitalMoment 1) siteProjector 0 1)))
      (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
        (QuantumTheory.ConservationLaw.bondTransport (QuantumTheory.ConservationLaw.heisenbergScale 1)
          (hopping t) 1 siteProjector 0 1))) := by
  unfold orbitalChargeResponseChannel
  rw [outgoingBondFlux_zero_eq_bondTransport, chargeBondSource_eq_bondTransport]

private abbrev orbitalBasis := EuclideanSpace.basisFun (Fin 4) ℂ

/-- On exterior degrees the one-particle sign acts on each occupied orbital.
The definition is the existing unitary exterior lift, including vacuum. -/
noncomputable def orbitalFockParity : OrbitalFock ≃ₗᵢ[ℂ] OrbitalFock :=
  finiteHilbertMap orbitalBasis orbitalBasis orbitalParity

private theorem orbitalFockParity_conj
    (A B : OneParticleSpace →L[ℂ] OneParticleSpace)
    (h : orbitalParity.conjStarAlgEquiv A = B) :
    orbitalFockParity.conjStarAlgEquiv (finiteSecondQuantization A) = finiteSecondQuantization B := by
  have hAB (x : OneParticleSpace) : orbitalParity (A x) = B (orbitalParity x) := by
    have h' := congrArg (fun D : OneParticleSpace →L[ℂ] OneParticleSpace => D (orbitalParity x)) h
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'
  exact finiteHilbertMap_conj_dGamma_of_basis orbitalBasis.toBasis orbitalBasis
    LinearMap.id (fun _ => rfl) orbitalParity orbitalParity.toLinearEquiv.toLinearMap
    (by ext; rfl) A.toLinearMap B.toLinearMap hAB

private theorem orbitalFockParity_hamiltonian (Δ t : ℝ) :
    orbitalFockParity.conjStarAlgEquiv (orbitalFreeSystem Δ t).hamiltonian.1 =
      (orbitalFreeSystem Δ t).hamiltonian.1 :=
  orbitalFockParity_conj _ _ (orbitalParity_hamiltonian Δ t)

/-- The actual mixed fixed-observable retarded kernel is zero at every pair
of times in any state invariant under the Fock orbital-sign symmetry. -/
theorem orbitalChargeResponseChannel_retardedKernel_eq_zero
    (Δ t : ℝ) (expectation : (OrbitalFock →L[ℂ] OrbitalFock) →L[ℂ] ℂ)
    (hω : ∀ A : OrbitalFock →L[ℂ] OrbitalFock, expectation (orbitalFockParity.conjStarAlgEquiv A) = expectation A)
    (τ s : ℝ) :
    (orbitalChargeResponseChannel t).retardedKernel (freePropagatorGroup (orbitalFreeSystem Δ t))
      (orbitalFreeSystem Δ t).hbar expectation τ s = 0 := by
  let channel := orbitalChargeResponseChannel t
  let U := freePropagatorGroup (orbitalFreeSystem Δ t)
  let Φ := orbitalFockParity.conjStarAlgEquiv
  have hU := freePropagatorGroup_fixed_of_hamiltonian_fixed (orbitalFreeSystem Δ t)
    Φ (orbitalFockParity_hamiltonian Δ t)
  have hA : Φ channel.measured = -channel.measured := by
    change Φ (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux t 0))) =
      -(finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux t 0)))
    rw [← map_neg]
    exact orbitalFockParity_conj _ _ (orbitalParity_outgoingBondFlux t)
  have hB : Φ channel.source = channel.source := orbitalFockParity_conj _ _ (orbitalParity_chargeBondSource t)
  have h := commutatorSusceptibility_symmetry U Φ hU
    (orbitalFreeSystem Δ t).hbar expectation hω channel.measured channel.source τ s
  rw [hA, hB] at h
  have hz : commutatorSusceptibility U (orbitalFreeSystem Δ t).hbar
      expectation channel.measured channel.source τ s = 0 := by
    apply CharZero.neg_eq_self_iff.mp
    simpa only [commutatorSusceptibility, map_neg, neg_lie, mul_neg] using h
  change (if s ≤ τ then commutatorSusceptibility U (orbitalFreeSystem Δ t).hbar
    expectation channel.measured channel.source τ s else 0) = 0
  rw [hz, ite_self]

private theorem orbitalChargeResponseChannel_retardedKernel_gibbs_eq_zero
    (Δ t β τ s : ℝ) :
    let sys := orbitalFreeSystem Δ t
    (orbitalChargeResponseChannel t).retardedKernel (freePropagatorGroup sys) sys.hbar
      (QuantumTheory.gibbsState sys.hamiltonian β).expectation τ s = 0 := by
  intro sys
  let ρ := QuantumTheory.gibbsState sys.hamiltonian β
  have hρ : orbitalFockParity.conjStarAlgEquiv ρ.op = ρ.op :=
    QuantumTheory.gibbsState_op_fixed_of_hamiltonian_fixed sys.hamiltonian β
      orbitalFockParity.conjStarAlgEquiv
      orbitalFockParity.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous
      (orbitalFockParity_hamiltonian Δ t)
  exact orbitalChargeResponseChannel_retardedKernel_eq_zero Δ t ρ.expectation
    (ρ.expectation_conjStarAlgEquiv_of_fixed orbitalFockParity hρ) τ s

/-- In the full Gibbs state the symmetry is derived from the actual
one-particle Hamiltonian. The fixed measurement has no contact by definition;
the separately modeled displacement contacts are treated in the one-particle model. -/
theorem orbitalChargeResponseChannel_causalResponse_gibbs_eq_zero
    (Δ t β : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    let sys := orbitalFreeSystem Δ t
    have hK : ∀ s, (orbitalChargeResponseChannel t).retardedKernel (freePropagatorGroup sys)
        sys.hbar (QuantumTheory.gibbsState sys.hamiltonian β).expectation τ s = 0 :=
      orbitalChargeResponseChannel_retardedKernel_gibbs_eq_zero Δ t β τ
    have hi : IntervalIntegrable (fun s => (f s : ℂ) *
        (orbitalChargeResponseChannel t).retardedKernel (freePropagatorGroup sys) sys.hbar
          (QuantumTheory.gibbsState sys.hamiltonian β).expectation τ s) MeasureTheory.volume 0 τ := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr ?_
      intro s _
      simp only [hK, mul_zero]
    (orbitalChargeResponseChannel t).causalResponse (freePropagatorGroup sys) sys.hbar
      (QuantumTheory.gibbsState sys.hamiltonian β).expectation f τ hi = 0 := by
  intro sys hK hi
  unfold ResponseChannel.causalResponse
  simp only [hK, mul_zero, intervalIntegral.integral_zero, zero_add]
  exact ResponseChannel.fixed_contactExpectation _ _ _ _ _

end
end SecondQuantization.Fermionic.Validation.TwoSiteOrbitalResponse
