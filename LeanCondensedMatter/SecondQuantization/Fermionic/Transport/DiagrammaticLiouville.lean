import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticMatsubaraBoundary
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.PeierlsChannel
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonGibbs
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Gibbs
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Liouville
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.LiouvilleTaylor
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option linter.style.header false

/-!
# The finite Peierls coupling germ at nonreal energy

The finite Peierls response with its mixed contact is represented by the Liouville
resolvent and the normalized complex Gibbs trace of `Hλ − μN`. For real coupling the
number-conserving interaction allows the current to evolve with `Hλ` while the
thermal state retains the chemical potential.
Real-coupling self-adjointness suffices: the eigenbasis used to check equality need not vary
analytically. At a positive Matsubara energy the resulting Taylor series is the existing
integrated grouped Dyson coefficient series plus the normalized contact series. The identity
principle is in the coupling variable, not a continuation from discrete frequencies.

The order and spectral sign follow Rostami et al., arXiv:2102.04425, Eqs. (5), (7), (39)–(41)
with the source convention `-F B`. The Peierls vertices retain the conventions of
Nourafkan–Tremblay, arXiv:1807.03852, Eqs. (11), (12), (14). The quenched response averages already-normalized sample channels, and the
affine inverse coefficients keep their ordered insertion and separate contact.
At zero Matsubara index the thermal series cancels directly under the position
commutation hypothesis. This uses no Liouville inverse at zero.
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap Filter
open scoped Topology BigOperators
open AlgebraicFock (finiteHilbertDgamma)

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

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]
  {r : ℕ}

local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
local notation "Op" => (Fock →L[ℂ] Fock)

/-- The chemical potential shifts the generator by `−μN` at every coupling. -/
theorem peierlsCouplingHamiltonian_eq_sub
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (μ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ) :
    peierlsCouplingHamiltonian b K μ g lam =
      peierlsCouplingHamiltonian b K 0 g lam - (μ : ℂ) • finiteHilbertDgamma b LinearMap.id := by
  simp only [peierlsCouplingHamiltonian, Complex.ofReal_zero, zero_smul, sub_zero, map_add]
  change finiteHilbertDgamma b (K - (μ : ℂ) • LinearMap.id) + _ =
    finiteHilbertDgamma b K + _ - _
  rw [map_sub, map_smul, sub_add_eq_add_sub]

/-- Removing the real chemical-potential shift preserves self-adjointness. -/
theorem isSelfAdjoint_peierlsCouplingHamiltonian_iff
    {b : Module.Basis Mode ℂ (Site →₀ ℂ)} {K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)}
    {μ : ℝ} {g : Common.NumberConservingVertexLabel Mode r → ℂ} {lam : ℂ} :
    IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g lam) ↔
      IsSelfAdjoint (peierlsCouplingHamiltonian b K 0 g lam) := by
  have hN : IsSelfAdjoint (finiteHilbertDgamma b LinearMap.id) := by
    rw [isSelfAdjoint_iff]
    exact AlgebraicFock.star_finiteHilbertOperator_dGamma_of_matrix b LinearMap.id LinearMap.id
      (by intro i j; simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm])
  have hμ : IsSelfAdjoint (μ : ℂ) := by simp [isSelfAdjoint_iff]
  rw [peierlsCouplingHamiltonian_eq_sub]
  refine ⟨fun h => ?_, fun h => h.sub (hμ.smul hN)⟩
  simpa only [sub_add_cancel] using h.add (hμ.smul hN)

private theorem number_commutes_oneBody
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (X : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    Commute (finiteHilbertDgamma b LinearMap.id) (finiteHilbertDgamma b X) :=
  (commute_iff_lie_eq.mpr (AlgebraicFock.totalNumberOperator_commutes_dGamma _ X)).map
    (AlgebraicFock.finiteHilbertOperatorAlgEquiv b)

/-- Every interaction in the Peierls family preserves total particle number. -/
theorem number_commutes_peierlsCouplingHamiltonian
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (μ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ) :
    Commute (finiteHilbertDgamma b LinearMap.id) (peierlsCouplingHamiltonian b K μ g lam) := by
  have hN : finiteHilbertDgamma b LinearMap.id =
      Common.finiteHilbertOperatorAlgEquiv (totalNumberOperator (Mode := Mode)) :=
    congrArg (fun T => Common.finiteHilbertOperatorAlgEquiv T)
      (AlgebraicFock.occupationConjugate_totalNumberOperator b)
  rw [peierlsCouplingHamiltonian, map_add, map_smul]
  refine (number_commutes_oneBody b (K - (μ : ℂ) • LinearMap.id)).add_right ?_
  rw [hN]
  exact ((totalNumberOperator_commutes_ladderInteractionOn Finset.univ g).map
    Common.finiteHilbertOperatorAlgEquiv).smul_right lam

/-- The single finite Peierls germ evaluated at the chosen complex energy.
Its current and contact vertices stay fixed as the interaction coupling varies. -/
def peierlsLiouvilleResponse (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (β μ q hbar : ℝ) [NeZero hbar]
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

/-- At real coupling and positive switching the causal current evolves under the
physical interacting Hamiltonian. The Gibbs state uses `Hλ − μN` for both the
commutator and the mixed contact. -/
theorem peierlsLiouvilleResponse_ofReal_eq_causal
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) [NeZero hbar] (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (t ω η : ℝ) (hη : 0 < η)
    (ht : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    let physical : BoundedFreeSystem Fock :=
      ⟨⟨_, isSelfAdjoint_peierlsCouplingHamiltonian_iff.mp ht⟩, hbar, hhbar⟩
    let channel := peierlsResponseChannel b geometry measured source K hbar q
    peierlsLiouvilleResponse b geometry measured source K β μ q hbar g
        (Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)) (t : ℂ) =
      channel.infiniteTimeAdiabaticResponse (_hbar_ne := ⟨hhbar.ne'⟩) (freePropagatorGroup physical) hbar
        (gibbsState ⟨_, ht⟩ β).expectation ω η
        (adiabaticIntegrable_of_bounded_pos physical _ _ _ ω η hη).lag := by
  intro physical channel
  let system := realPeierlsSystem b K μ hbar hhbar g t ht
  let C := -((μ : ℂ) • finiteHilbertDgamma b LinearMap.id)
  have hshift : system.hamiltonian.1 = physical.hamiltonian.1 + C :=
    (peierlsCouplingHamiltonian_eq_sub b K μ g t).trans (sub_eq_add_neg _ _)
  have hCH : Commute C physical.hamiltonian.1 :=
    ((number_commutes_peierlsCouplingHamiltonian b K 0 g t).smul_left (μ : ℂ)).neg_left
  have hCA : Commute C channel.measured :=
    ((number_commutes_oneBody b
      (LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K measured)).smul_left
        (μ : ℂ)).neg_left
  have horbit := heisenbergEvolution_eq_of_commutingShift system physical rfl C channel.measured
    hshift hCH hCA
  change channel.liouvilleResponse system.hamiltonian.1
      (Common.finiteComplexGibbsFunctional system.hamiltonian.1 β) _ =
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup physical) system.hbar
      (gibbsState system.hamiltonian β).expectation ω η
      (adiabaticIntegrable_of_bounded_pos physical _ _ _ ω η hη).lag
  let data := EnergyEigenbasisLehmannData.ofGibbs system β
  rw [Common.finiteComplexGibbsFunctional_eq_gibbs_expectation,
    gibbsState_eq_eigenbasisDensityOperator system data β (fun _ => rfl),
    Complex.ofReal_mul, Complex.ofReal_mul]
  refine (channel.infiniteTimeAdiabaticResponse_eq_liouvilleResponse system data ω η hη).symm.trans ?_
  simp only [ResponseChannel.infiniteTimeAdiabaticResponse, commutatorSusceptibility,
    horbit, heisenbergEvolution_zero]

private theorem analyticAt_peierlsCouplingHamiltonian
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (μ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ) :
    AnalyticAt ℂ (peierlsCouplingHamiltonian b K μ g) 0 := by
  unfold peierlsCouplingHamiltonian
  simp only [map_add, map_smul]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem analyticAt_peierlsCouplingGibbsFunctional
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0)) :
    AnalyticAt ℂ (fun t => Common.finiteComplexGibbsFunctional
      (peierlsCouplingHamiltonian b K μ g t) β) 0 := by
  let H := peierlsCouplingHamiltonian b K μ g
  let H₀ : Observable Fock := ⟨H 0, h₀⟩
  have hZ : finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • H 0)) ≠ 0 := by
    change finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • H₀.1)) ≠ 0
    rw [← gibbsOp_eq_exp, finiteDimensionalOperatorTrace_gibbsOp]
    let G := gibbsOp H₀ β
    have hp := (isTraceClass_of_finiteDimensional G).realTrace_pos
      (gibbsOp_isPositive H₀ β) (gibbsOp_ne_zero H₀ β)
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  exact Common.analyticAt_finiteComplexGibbsFunctional H β 0
    (analyticAt_peierlsCouplingHamiltonian b K μ g) hZ

/-- The finite Peierls response is holomorphic in the coupling at zero for every nonreal
energy. The nonzero partition trace and gap-shift invertibility follow at the physical,
self-adjoint center rather than being supplied as independent numerical conditions. -/
theorem analyticAt_peierlsLiouvilleResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) [NeZero hbar]
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0)) :
    AnalyticAt ℂ (peierlsLiouvilleResponse b geometry measured source K β μ q hbar g z) 0 := by
  exact (peierlsResponseChannel b geometry measured source K hbar q).analyticAt_liouvilleResponse
    (analyticAt_peierlsCouplingHamiltonian b K μ g)
    (analyticAt_peierlsCouplingGibbsFunctional b K β μ g h₀) z
    (isUnit_liouvilleShift h₀ hz)

/-- Static cancellation holds at each order of the coupling expansion.
The coefficient formula in `coeff_taylorSeries_peierlsThermalResponse_eq_sum_preconnected`
then pairs the sum of connected current diagrams with the normalized contact.
Only the real-coupling Hamiltonians near the origin must be self-adjoint. -/
theorem taylorSeries_peierlsThermalResponse_static_eq_zero
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ)))
    (hV : Commute (Common.finiteHilbertOperatorAlgEquiv
      (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
      (finiteHilbertDgamma b (SiteGeometry.directionalPosition geometry measured))) :
    PowerSeries.taylorSeries
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' 0 g) = 0 := by
  trans PowerSeries.taylorSeries (fun _ => 0)
  · apply taylorSeries_eq_of_eventually_eq_real
      (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse b geometry measured source
        K ε β μ q hbar hβ 0 g 0).1 analyticAt_const
    filter_upwards [hreal] with t ht
    exact peierlsThermalResponse_static_eq_zero_of_commute_position b geometry measured source
      K ε β μ q hbar hβ.ne' hhbar g t hK ht hV
  · ext n
    rw [PowerSeries.taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_const]
    cases n <;> simp

/-- At strictly positive Matsubara energy, the Peierls Liouville germ has exactly the
Taylor series of the thermally normalized grouped Dyson response. Combining this equality
with `analyticAt_and_coeff_taylorSeries_peierlsThermalResponse` yields each integrated
connected coefficient plus its one-insertion contact coefficient. -/
theorem taylorSeries_peierlsLiouvilleResponse_at_matsubara
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (hhbar : 0 < hbar) (m : ℤ) (hm : 0 < m)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    let ν := 2 * Real.pi * (m : ℝ) / β
    PowerSeries.taylorSeries
      (peierlsLiouvilleResponse b geometry measured source K β μ q hbar g (Complex.I * (ν : ℂ))) =
      PowerSeries.taylorSeries (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g) := by
  intro ν
  have hν : 0 < ν := by unfold ν; positivity
  have hz : (Complex.I * (ν : ℂ)).im ≠ 0 := by simpa [Complex.mul_im] using hν.ne'
  have h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0) := by
    simpa only [Complex.ofReal_zero] using hreal.self_of_nhds
  apply taylorSeries_eq_of_eventually_eq_real
    (analyticAt_peierlsLiouvilleResponse b geometry measured source K β μ q hbar g hz h₀)
    (analyticAt_peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ m g)
  filter_upwards [hreal] with t ht
  let system := realPeierlsSystem b K μ hbar hhbar g t ht
  let channel := peierlsResponseChannel b geometry measured source K hbar q
  let data := EnergyEigenbasisLehmannData.ofGibbs system β
  letI : Nonempty (Fin (Module.finrank ℂ Fock)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hthermal := peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode b geometry measured
    source K ε β μ q hβ.ne' m g (t : ℂ) system hK rfl data (fun _ => rfl)
  dsimp only at hthermal
  rw [ite_eq_right hm.ne', zero_mul, add_zero] at hthermal
  change channel.liouvilleResponse system.hamiltonian.1
      (Common.finiteComplexGibbsFunctional system.hamiltonian.1 β) (Complex.I * (ν : ℂ)) = _
  rw [Common.finiteComplexGibbsFunctional_eq_gibbs_expectation,
    gibbsState_eq_eigenbasisDensityOperator system data β (fun _ => rfl),
    channel.liouvilleResponse_eq_finiteComplexEnergyResponse system data hz]
  exact hthermal.symm

/-- At arbitrary real frequency and positive switching rate, the finite sample
sum of the Liouville conductivities is the sum of the actual causal Peierls
conductivities. The sample's Gibbs trace is normalized before averaging;
with probability weights this is quenched. The source variation is included
once per sample, before the usual volume and electric-field conversion. -/
theorem finiteWeightedSum_peierlsLiouvilleConductivity_ofReal_eq_causal
    {Ω : Type*} [Fintype Ω] (weight : Ω → ℂ) (volume : QuantumTheory.Transport.PositiveVolume)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) [NeZero hbar] (hhbar : 0 < hbar)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ) (t ω η : ℝ)
    (hη : 0 < η) (ht : ∀ s, IsSelfAdjoint (peierlsCouplingHamiltonian (b s) (K s) μ (g s) (t : ℂ))) :
    let physical (s : Ω) : BoundedFreeSystem Fock :=
      ⟨⟨_, isSelfAdjoint_peierlsCouplingHamiltonian_iff.mp (ht s)⟩, hbar, hhbar⟩
    let channel := fun s => peierlsResponseChannel (b s) geometry measured source (K s) hbar q
    let z := Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)
    let σ := QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
    LinearMap.finiteWeightedSum weight (fun s =>
      σ (peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s) z (t : ℂ))) =
    LinearMap.finiteWeightedSum weight (fun s =>
      σ ((channel s).infiniteTimeAdiabaticResponse (_hbar_ne := ⟨hhbar.ne'⟩) (freePropagatorGroup (physical s)) hbar
        (gibbsState ⟨_, ht s⟩ β).expectation ω η
        (adiabaticIntegrable_of_bounded_pos (physical s) _ _ _ ω η hη).lag)) := by
  intro physical channel z σ
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext s
  exact congrArg σ (peierlsLiouvilleResponse_ofReal_eq_causal (b s) geometry measured source
    (K s) β μ q hbar hhbar (g s) t ω η hη (ht s))

/-- At any fixed nonreal energy, every averaged Peierls coupling coefficient
is a finite average of the ordered Liouville inverse coefficients convolved
with that sample's normalized Gibbs coefficients, plus the separate contact.
The Gibbs germs are constructed at the self-adjoint centers, not assumed. -/
theorem coeff_taylorSeries_finiteWeightedSum_peierlsLiouvilleResponse
    {Ω : Type*} [Fintype Ω] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) [NeZero hbar]
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (h₀ : ∀ s, IsSelfAdjoint (peierlsCouplingHamiltonian (b s) (K s) μ (g s) 0)) :
    let H := fun s => peierlsCouplingHamiltonian (b s) (K s) μ (g s)
    let channel := fun s => peierlsResponseChannel (b s) geometry measured source (K s) hbar q
    let V := fun s => Common.finiteHilbertOperatorAlgEquiv
      (Common.ladderInteractionOn Finset.univ create annihilate
        Common.NumberConservingVertexLabel.localLeg (g s))
    ∃ p : Ω → FormalMultilinearSeries ℂ ℂ (Op →L[ℂ] ℂ),
      (∀ s, HasFPowerSeriesAt (fun t => Common.finiteComplexGibbsFunctional (H s t) β) (p s) 0) ∧
      ∀ n, PowerSeries.coeff n (PowerSeries.taylorSeries (fun t => LinearMap.finiteWeightedSum weight
        (fun s => peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s) z t))) =
      LinearMap.finiteWeightedSum weight (fun s =>
        (∑ ij ∈ Finset.antidiagonal n,
          let X := liouvilleNeumannCoefficient (H s 0) (V s) z ij.2 (channel s).source
          (p s).coeff ij.1 (X * (channel s).measured - (channel s).measured * X)) +
        (p s).coeff n (channel s).observableVariation) := by
  classical
  intro H channel V
  have hg (s : Ω) : ∃ p : FormalMultilinearSeries ℂ ℂ (Op →L[ℂ] ℂ),
      HasFPowerSeriesAt (fun t => Common.finiteComplexGibbsFunctional (H s t) β) p 0 :=
    analyticAt_peierlsCouplingGibbsFunctional (b s) (K s) β μ (g s) (h₀ s)
  choose p hp using hg
  refine ⟨p, hp, fun n => ?_⟩
  let F (s : Ω) := peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s) z
  change PowerSeries.coeff n (PowerSeries.taylorSeries
      (fun t => LinearMap.finiteWeightedSum weight (fun s => F s t))) = _
  rw [PowerSeries.taylorSeries_finiteWeightedSum weight F (fun s =>
    analyticAt_peierlsLiouvilleResponse (b s) geometry measured source (K s)
      β μ q hbar (g s) hz (h₀ s)), LinearMap.map_finiteWeightedSum]
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext s
  have hs := isUnit_liouvilleShift (h₀ s) hz
  have ha (t : ℂ) : H s t = H s 0 + t • V s := by
    simp only [H, V, peierlsCouplingHamiltonian, map_add, map_smul, zero_smul, add_zero]
  have hF :
      F s = fun t => (channel s).liouvilleResponse (H s 0 + t • V s)
        (Common.finiteComplexGibbsFunctional (H s t) β) z := by
    funext t
    change (channel s).liouvilleResponse (H s t)
          (Common.finiteComplexGibbsFunctional (H s t) β) z = _
    exact congrArg (fun X => (channel s).liouvilleResponse X
      (Common.finiteComplexGibbsFunctional (H s t) β) z) (ha t)
  rw [hF]
  exact (channel s).coeff_taylorSeries_liouvilleResponse_affine (H s 0) (V s) z hs (hp s) n

/-- On the positive Matsubara grid this same sample-averaged response germ
is the grouped Dyson thermal response germ. This is an equality at the indicated
energies, not a determination of arbitrary-frequency functions from samples. -/
theorem taylorSeries_finiteWeightedSum_peierlsLiouvilleResponse_at_matsubara
    {Ω : Type*} [Fintype Ω] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (hhbar : 0 < hbar)
    (m : ℤ) (hm : 0 < m) (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ)
    (hK : ∀ s i, K s (b s i) = (ε s i : ℂ) • b s i)
    (hreal : ∀ s, ∀ᶠ t : ℝ in 𝓝 0,
      IsSelfAdjoint (peierlsCouplingHamiltonian (b s) (K s) μ (g s) (t : ℂ))) :
    let ν := 2 * Real.pi * (m : ℝ) / β
    PowerSeries.taylorSeries (fun t => LinearMap.finiteWeightedSum weight (fun s =>
      peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s)
        (Complex.I * (ν : ℂ)) t)) =
    PowerSeries.taylorSeries (fun t => LinearMap.finiteWeightedSum weight (fun s =>
      peierlsThermalResponse (b s) geometry measured source (K s) (ε s) β μ q hbar hβ.ne' m (g s) t)) := by
  intro ν
  let F (s : Ω) := peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s)
    (Complex.I * (ν : ℂ))
  let G (s : Ω) := peierlsThermalResponse (b s) geometry measured source (K s) (ε s)
    β μ q hbar hβ.ne' m (g s)
  have hν : 0 < ν := by unfold ν; positivity
  have hz : (Complex.I * (ν : ℂ)).im ≠ 0 := by simpa [Complex.mul_im] using hν.ne'
  have hf (s : Ω) : AnalyticAt ℂ (F s) 0 :=
    analyticAt_peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s) hz
      (by simpa only [Complex.ofReal_zero] using (hreal s).self_of_nhds)
  have hg (s : Ω) : AnalyticAt ℂ (G s) 0 :=
    analyticAt_peierlsThermalResponse (b s) geometry measured source
      (K s) (ε s) β μ q hbar hβ m (g s)
  change PowerSeries.taylorSeries (fun t => LinearMap.finiteWeightedSum weight (fun s => F s t)) =
    PowerSeries.taylorSeries (fun t => LinearMap.finiteWeightedSum weight (fun s => G s t))
  rw [PowerSeries.taylorSeries_finiteWeightedSum weight F hf,
    PowerSeries.taylorSeries_finiteWeightedSum weight G hg]
  apply congrArg (LinearMap.finiteWeightedSum weight (E := PowerSeries ℂ))
  funext s
  exact taylorSeries_peierlsLiouvilleResponse_at_matsubara (b s) geometry measured source (K s)
    (ε s) β μ q hbar hβ hhbar m hm (g s) (hK s) (hreal s)

end
end SecondQuantization.Fermionic.Transport
