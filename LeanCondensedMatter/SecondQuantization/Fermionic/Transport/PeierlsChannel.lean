import LeanCondensedMatter.QuantumTheory.Dynamics.Peierls
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.Transport.FiniteConductivityTable.Eigenbasis
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian

set_option linter.style.header false

/-!
# Peierls current as a charge displacement derivative

For exact site-coordinate differences the uniform source couples to the current.
The derivative of the measured current gives the mixed contact
([Nourafkan–Tremblay, Eqs. (11), (12), (14)](https://arxiv.org/pdf/1807.03852#page=4)).
A source-independent interaction commuting with the measured position leaves
both operators unchanged. Compare [Giuliani et al., Eq. (2.15)](https://arxiv.org/pdf/1511.04047#page=6).
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase
open QuantumTheory QuantumTheory.LinearResponse
open LinearMap (oneParticleMixedDirectionalContact)

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]

/-- Lift the two directional currents and the mixed source variation in one occupation basis. -/
def peierlsResponseChannel (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hbar q : ℝ) [NeZero hbar] :
    ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)) :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
  ⟨AlgebraicFock.finiteHilbertDgamma b (J measured), AlgebraicFock.finiteHilbertDgamma b (J source),
    AlgebraicFock.finiteHilbertDgamma b (oneParticleMixedDirectionalContact geometry hbar q K measured source)⟩

/-- In site coordinates a density-density interaction and every component of
the many-body position are diagonal in the same occupation basis. -/
theorem densityDensityInteractionHamiltonian_commutes_position [LinearOrder Site] [Fintype Site]
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ) (U : Site → Site → ℝ) :
    Commute (Common.finiteHilbertOperatorAlgEquiv (densityDensityInteractionHamiltonian U))
      (boundedOneBodyOperator (SiteGeometry.directionalPosition geometry direction)) := by
  let X := SiteGeometry.directionalPosition geometry direction
  let x := fun i => (direction (geometry i) : ℂ)
  have hX : ∀ i, X ((Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ)) i) =
      x i • (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ)) i :=
    fun i => Finsupp.diagonalOperator_single x i
  change Commute _ (Common.finiteHilbertOperatorAlgEquiv
    (AlgebraicFock.occupationConjugate Finsupp.basisSingleOne
      (AlgebraicFock.dGamma (Site →₀ ℂ) X)))
  rw [AlgebraicFock.occupationConjugate_dGamma_eq_diagonalOperator _ X x hX]
  refine Commute.map ?_ Common.finiteHilbertOperatorAlgEquiv
  unfold densityDensityInteractionHamiltonian
  exact (Commute.all _ _).map Finsupp.diagonalOperator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The charge displacement gives the measured current and its actual variation
for any additional term commuting with the measured position. The source
current is fixed by the hopping. The two directions may differ. -/
theorem peierlsResponseChannel_eq_ofDisplacement (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (μ hbar q : ℝ) [NeZero hbar]
    (V : Common.FiniteHilbertFock (Occupation Mode) →L[ℂ] Common.FiniteHilbertFock (Occupation Mode))
    (hV : Commute V (AlgebraicFock.finiteHilbertDgamma b
      (SiteGeometry.directionalPosition geometry measured))) :
    let d := AlgebraicFock.finiteHilbertDgamma b
    let X := SiteGeometry.directionalPosition geometry measured
    let B := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K source
    peierlsResponseChannel b geometry measured source K hbar q =
      ResponseChannel.ofDisplacement hbar (d (K - (μ : ℂ) • LinearMap.id) + V)
        (d ((q : ℂ) • X)) (d B) 1 := by
  intro d X B
  let c := PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ)
  have hc : (q : ℂ) * ConservationLaw.heisenbergScale hbar = c := by
    unfold ConservationLaw.heisenbergScale c PeierlsPhase.peierlsCoupling
    ring
  have hshift : ⁅K - (μ : ℂ) • LinearMap.id, X⁆ = ⁅K, X⁆ := by
    apply LinearMap.ext
    intro v
    change K (X v) - (μ : ℂ) • X v - X (K v - (μ : ℂ) • v) = K (X v) - X (K v)
    rw [map_sub, map_smul, sub_sub_sub_cancel_right]
  change ResponseChannel.mk (d (c • ⁅K, X⁆)) (d B) (d (c • ⁅-B, X⁆)) = _
  change Commute V (d X) at hV
  simp only [ResponseChannel.ofDisplacement, Complex.ofReal_one, one_mul, map_smul,
    ConservationLaw.heisenbergDerivation_apply, smul_smul, hc, add_lie,
    commute_iff_lie_eq.mp hV, add_zero, ← d.map_lie, hshift, ← map_neg]

/-- Static cancellation of the current correlation and mixed contact in a
finite energy ensemble with equal populations inside each eigenspace. The
one-particle coordinates need not diagonalize the hopping. -/
theorem peierlsResponseChannel_static_eq_zero {ι : Type*} [Fintype ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (μ q : ℝ)
    (V : Common.FiniteHilbertFock (Occupation Mode) →L[ℂ] Common.FiniteHilbertFock (Occupation Mode))
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hH : system.hamiltonian.1 = AlgebraicFock.finiteHilbertDgamma b (K - (μ : ℂ) • LinearMap.id) + V)
    (hV : Commute V (AlgebraicFock.finiteHilbertDgamma b
      (SiteGeometry.directionalPosition geometry measured)))
    (data : EnergyEigenbasisLehmannData system ι)
    (hdeg : ∀ i j, data.energy i = data.energy j → data.probability i = data.probability j) :
    (peierlsResponseChannel b geometry measured source K system.hbar q).finiteComplexEnergyResponse
      system data 0 = 0 := by
  let D := AlgebraicFock.finiteHilbertDgamma b
    ((q : ℂ) • SiteGeometry.directionalPosition geometry measured)
  let B := AlgebraicFock.finiteHilbertDgamma b
    (LinearMap.oneParticleDirectionalCurrent geometry (system.hbar : ℂ) (q : ℂ) K source)
  have hc := peierlsResponseChannel_eq_ofDisplacement b geometry measured source K μ system.hbar q V hV
  dsimp only at hc
  rw [← hH] at hc
  rw [hc]
  have h := QuantumTheory.Transport.displacement_staticLehmann_add_contact_eq_zero system data D B hdeg
  dsimp only at h
  rw [← finiteLehmannTableResponse_ofEigenbasis,
    finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ system.hbar_pos.ne'] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_add] at h
  exact h

end
end SecondQuantization.Fermionic.Transport
