import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option linter.style.header false

/-!
# The finite Peierls coupling germ at nonreal energy

For the same affine grand-canonical Hamiltonian, the actual finite Peierls response with its
mixed contact is represented by the Liouville resolvent and the normalized complex Gibbs trace.
Real-coupling self-adjointness suffices: the eigenbasis used to check equality need not vary
analytically. At a positive Matsubara energy the resulting Taylor series is the existing
integrated grouped Dyson coefficient series plus the normalized contact series. The identity
principle is in the coupling variable, not a continuation from discrete frequencies.

The order and spectral sign follow Rostami et al., arXiv:2102.04425, Eqs. (5), (7), (39)–(41)
with the source convention `-F B`. The Peierls vertices retain the conventions of
Nourafkan–Tremblay, arXiv:1807.03852, Eqs. (11), (12), (14). No zero-index or zero-switching
identity is part of the germ comparison.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap Filter
open scoped Topology

noncomputable section

private theorem taylorSeries_eq_of_eventually_eq_real {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (heq : ∀ᶠ t : ℝ in 𝓝 0, f (t : ℂ) = g (t : ℂ)) :
    PowerSeries.taylorSeries f = PowerSeries.taylorSeries g := by
  have hcoe : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hcont : ContinuousWithinAt (fun t : ℝ => (t : ℂ)) {0}ᶜ 0 :=
      Complex.continuous_ofReal.continuousWithinAt
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [ContinuousWithinAt, Complex.ofReal_zero] using hcont) ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
    simpa using ht
  have hevent := (hf.frequently_eq_iff_eventually_eq hg).mp
    (hcoe.frequently ((heq.filter_mono nhdsWithin_le_nhds).frequently))
  obtain ⟨p, hp⟩ := hf
  rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hp,
    PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt (hp.congr hevent)]

private def finiteGibbsData {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (system : BoundedFreeSystem H) (β : ℝ) :
    EnergyEigenbasisLehmannData system (Fin (Module.finrank ℂ H)) := by
  letI : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let h := system.hamiltonian.2.isSymmetric
  let E := h.eigenvalues rfl
  exact {
    basis := (h.eigenvectorBasis rfl).toHilbertBasis
    energy := E
    hamiltonian_apply_basis := by
      intro i
      simp only [OrthonormalBasis.coe_toHilbertBasis]
      change (system.hamiltonian.1 : H →ₗ[ℂ] H) ((h.eigenvectorBasis rfl) i) =
        (E i : ℂ) • (h.eigenvectorBasis rfl) i
      exact h.apply_eigenvectorBasis rfl i
    probability := eigenbasisGibbsProbability E β
    probability_nonneg := eigenbasisGibbsProbability_nonneg E β
    probability_hasSum := hasSum_eigenbasisGibbsProbability E β (eigenbasisGibbsSummable_of_finite E β)
  }

private theorem finiteGibbsData_expectation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (system : BoundedFreeSystem H) (β : ℝ) :
    Common.finiteComplexGibbsFunctional system.hamiltonian.1 β =
      (eigenbasisNormalizedFunctional system (finiteGibbsData system β)).toContinuousLinearMap := by
  letI : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let d := finiteGibbsData system β
  ext A
  change Common.finiteComplexGibbsFunctional system.hamiltonian.1 β A =
    eigenbasisNormalizedFunctional system d A
  rw [Common.finiteComplexGibbsFunctional_eq_gibbs_expectation,
    gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β d.basis d.energy
      (eigenbasisGibbsSummable_of_finite d.energy β) d.hamiltonian_apply_basis,
    eigenbasisNormalizedFunctional_apply]
  apply DensityOperator.expectation_eq_tsum_diagonal
  intro i
  exact eigenbasisGibbsDensityOperator_apply_basis _ _ _ _ _

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]
  {r : ℕ}

local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
local notation "Op" => (Fock →L[ℂ] Fock)

/-- The same interacting grand-canonical Hamiltonian as in the Peierls thermal trace,
transported from the algebraic occupation representation to finite Hilbert operators. -/
def peierlsCouplingHamiltonian (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (μ : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ) : Op :=
  Common.finiteHilbertOperatorAlgEquiv
    (AlgebraicFock.occupationConjugate b
      (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
    lam • Common.fieldInteractionOn Finset.univ create annihilate
      Common.NumberConservingVertexLabel.localLeg g)

/-- The single finite Peierls germ evaluated at the chosen complex energy.
Its current and contact vertices stay fixed as the interaction coupling varies. -/
def peierlsLiouvilleResponse (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (β μ q hbar : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (z lam : ℂ) : ℂ :=
  let H := peierlsCouplingHamiltonian b K μ g lam
  (peierlsResponseChannel b geometry measured source K hbar q).liouvilleResponse
    H (Common.finiteComplexGibbsFunctional H β) z

private def realPeierlsSystem (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (μ hbar : ℝ) (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (t : ℝ)
    (ht : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    BoundedFreeSystem Fock :=
  ⟨⟨_, ht⟩, hbar, hhbar⟩

/-- For a real coupling, the Liouville expression at finite positive switching is the actual
causal Peierls channel with its normalized Gibbs state and unchanged mixed contact. -/
theorem peierlsLiouvilleResponse_ofReal_eq_causal
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (t ω η : ℝ) (hη : 0 < η)
    (ht : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    let system : BoundedFreeSystem Fock := ⟨⟨_, ht⟩, hbar, hhbar⟩
    let channel := peierlsResponseChannel b geometry measured source K hbar q
    peierlsLiouvilleResponse b geometry measured source K β μ q hbar g
        (Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)) (t : ℂ) =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) hbar
        (gibbsState system.hamiltonian β).toNormalizedFunctional ω η := by
  let system := realPeierlsSystem b K μ hbar hhbar g t ht
  let channel := peierlsResponseChannel b geometry measured source K hbar q
  have hstate : (gibbsState system.hamiltonian β).toNormalizedFunctional =
      eigenbasisNormalizedFunctional system (finiteGibbsData system β) := by
    apply NormalizedFunctional.ext
    rw [← finiteGibbsData_expectation system β]
    ext A
    change (gibbsState system.hamiltonian β).expectation A =
      Common.finiteComplexGibbsFunctional system.hamiltonian.1 β A
    exact (Common.finiteComplexGibbsFunctional_eq_gibbs_expectation system.hamiltonian β A).symm
  change channel.liouvilleResponse system.hamiltonian.1
      (Common.finiteComplexGibbsFunctional system.hamiltonian.1 β) _ =
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) hbar
      (gibbsState system.hamiltonian β).toNormalizedFunctional ω η
  rw [finiteGibbsData_expectation system β, hstate, Complex.ofReal_mul, Complex.ofReal_mul]
  exact (channel.infiniteTimeAdiabaticResponse_eq_liouvilleResponse system
    (finiteGibbsData system β) ω η hη).symm

/-- The finite Peierls response is holomorphic in the coupling at zero for every nonreal
energy. The nonzero partition trace and gap-shift invertibility follow at the physical,
self-adjoint center rather than being supplied as independent numerical conditions. -/
theorem analyticAt_peierlsLiouvilleResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0)) :
    AnalyticAt ℂ (peierlsLiouvilleResponse b geometry measured source K β μ q hbar g z) 0 := by
  let H := peierlsCouplingHamiltonian b K μ g
  let system : BoundedFreeSystem Fock := ⟨⟨H 0, h₀⟩, hbar, hhbar⟩
  have hH : AnalyticAt ℂ H 0 := by
    unfold H peierlsCouplingHamiltonian
    simp only [map_add, map_smul]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hZ : finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • H 0)) ≠ 0 := by
    change finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • system.hamiltonian.1)) ≠ 0
    rw [← gibbsOp_eq_exp, finiteDimensionalOperatorTrace_gibbsOp]
    let G := gibbsOp system.hamiltonian β
    have hp := (isTraceClass_of_finiteDimensional G).realTrace_pos
      (gibbsOp_isPositive system.hamiltonian β) (gibbsOp_ne_zero system.hamiltonian β)
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  exact (peierlsResponseChannel b geometry measured source K hbar q).analyticAt_liouvilleResponse hH
    (Common.analyticAt_finiteComplexGibbsFunctional H β 0 hH hZ) z
    (isUnit_liouvilleShift system (finiteGibbsData system β) hz)

/-- At strictly positive Matsubara energy, the Peierls Liouville germ has exactly the
Taylor series of the thermally normalized grouped Dyson response. Combining this equality
with `analyticAt_and_coeff_taylorSeries_peierlsThermalResponse` yields each integrated
connected coefficient plus its one-insertion contact coefficient. -/
theorem taylorSeries_peierlsLiouvilleResponse_at_matsubara
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar) (m : ℤ) (hm : 0 < m)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    let ν := 2 * Real.pi * (m : ℝ) / β
    PowerSeries.taylorSeries
      (peierlsLiouvilleResponse b geometry measured source K β μ q hbar g (Complex.I * (ν : ℂ))) =
      PowerSeries.taylorSeries (peierlsThermalResponse b geometry measured source K ε β μ q hbar m g) := by
  intro ν
  have hν : 0 < ν := by unfold ν; positivity
  have hz : (Complex.I * (ν : ℂ)).im ≠ 0 := by simpa [Complex.mul_im] using hν.ne'
  have h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0) := by
    simpa only [Complex.ofReal_zero] using hreal.self_of_nhds
  apply taylorSeries_eq_of_eventually_eq_real
    (analyticAt_peierlsLiouvilleResponse b geometry measured source K β μ q hbar hhbar g hz h₀)
    (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse b geometry measured source
      K ε β μ q hbar hβ m g 0).1
  filter_upwards [hreal] with t ht
  let system := realPeierlsSystem b K μ hbar hhbar g t ht
  let channel := peierlsResponseChannel b geometry measured source K hbar q
  let data := finiteGibbsData system β
  letI : Nonempty (Fin (Module.finrank ℂ Fock)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hthermal := peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode b geometry measured
    source K ε β μ q hβ.ne' m g (t : ℂ) system hK rfl data (fun _ => rfl)
  dsimp only at hthermal
  rw [ite_eq_right hm.ne', zero_mul, add_zero] at hthermal
  change channel.liouvilleResponse system.hamiltonian.1
      (Common.finiteComplexGibbsFunctional system.hamiltonian.1 β) (Complex.I * (ν : ℂ)) = _
  rw [finiteGibbsData_expectation, channel.liouvilleResponse_eq_finiteComplexEnergyResponse system data hz]
  exact hthermal.symm

end
end SecondQuantization.Fermionic.Transport
