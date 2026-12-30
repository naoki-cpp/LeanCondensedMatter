import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.LiouvilleTaylor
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
Nourafkan–Tremblay, arXiv:1807.03852, Eqs. (11), (12), (14). The quenched response averages already-normalized sample channels, and the
affine inverse coefficients keep their ordered insertion and separate contact. No zero-index or
zero-switching identity is part of the germ comparison.
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap Filter
open scoped Topology BigOperators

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

private theorem finiteGibbsData_density_expectation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (system : BoundedFreeSystem H) (β : ℝ) :
    (gibbsState system.hamiltonian β).expectation =
      (eigenbasisDensityOperator system (finiteGibbsData system β)).expectation := by
  letI : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let d := finiteGibbsData system β
  change (gibbsState system.hamiltonian β).expectation =
    (eigenbasisDensityOperator system d).expectation
  rw [gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β d.basis d.energy
    (eigenbasisGibbsSummable_of_finite d.energy β) d.hamiltonian_apply_basis,
    eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator system d β (fun _ => rfl)]

private theorem finiteGibbsData_expectation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (system : BoundedFreeSystem H) (β : ℝ) :
    Common.finiteComplexGibbsFunctional system.hamiltonian.1 β =
      ((eigenbasisDensityOperator system (finiteGibbsData system β)).expectation) := by
  ext A
  change Common.finiteComplexGibbsFunctional system.hamiltonian.1 β A =
    (eigenbasisDensityOperator system (finiteGibbsData system β)).expectation A
  rw [← finiteGibbsData_density_expectation]
  exact Common.finiteComplexGibbsFunctional_eq_gibbs_expectation system.hamiltonian β A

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
    lam • Common.ladderInteractionOn Finset.univ create annihilate
      Common.NumberConservingVertexLabel.localLeg g)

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

/-- For a real coupling, the Liouville expression at finite positive switching is the actual
causal Peierls channel with its normalized Gibbs state and unchanged mixed contact. -/
theorem peierlsLiouvilleResponse_ofReal_eq_causal
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (β μ q hbar : ℝ) [NeZero hbar] (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (t ω η : ℝ) (hη : 0 < η)
    (ht : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g (t : ℂ))) :
    let system : BoundedFreeSystem Fock := ⟨⟨_, ht⟩, hbar, hhbar⟩
    let channel := peierlsResponseChannel b geometry measured source K hbar q
    peierlsLiouvilleResponse b geometry measured source K β μ q hbar g
        (Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)) (t : ℂ) =
      channel.infiniteTimeAdiabaticResponse (_hbar_ne := ⟨hhbar.ne'⟩) (freePropagatorGroup system) hbar
        (gibbsState system.hamiltonian β).expectation ω η := by
  let system := realPeierlsSystem b K μ hbar hhbar g t ht
  let channel := peierlsResponseChannel b geometry measured source K hbar q
  change channel.liouvilleResponse system.hamiltonian.1
      (Common.finiteComplexGibbsFunctional system.hamiltonian.1 β) _ =
    channel.infiniteTimeAdiabaticResponse (_hbar_ne := ⟨hhbar.ne'⟩) (freePropagatorGroup system) hbar
      (gibbsState system.hamiltonian β).expectation ω η
  rw [finiteGibbsData_expectation, finiteGibbsData_density_expectation,
    Complex.ofReal_mul, Complex.ofReal_mul]
  exact (channel.infiniteTimeAdiabaticResponse_eq_liouvilleResponse system
    (finiteGibbsData system β) ω η hη).symm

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
    (β μ q hbar : ℝ) [NeZero hbar] (hhbar : 0 < hbar)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0)) :
    AnalyticAt ℂ (peierlsLiouvilleResponse b geometry measured source K β μ q hbar g z) 0 := by
  let H := peierlsCouplingHamiltonian b K μ g
  let system : BoundedFreeSystem Fock := ⟨⟨H 0, h₀⟩, hbar, hhbar⟩
  exact (peierlsResponseChannel b geometry measured source K hbar q).analyticAt_liouvilleResponse
    (analyticAt_peierlsCouplingHamiltonian b K μ g)
    (analyticAt_peierlsCouplingGibbsFunctional b K β μ g h₀) z
    (isUnit_liouvilleShift system (finiteGibbsData system β) hz)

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
    let system (s : Ω) : BoundedFreeSystem Fock := ⟨⟨_, ht s⟩, hbar, hhbar⟩
    let channel := fun s => peierlsResponseChannel (b s) geometry measured source (K s) hbar q
    let z := Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)
    let σ := QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
    LinearMap.finiteWeightedSum weight (fun s =>
      σ (peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar (g s) z (t : ℂ))) =
    LinearMap.finiteWeightedSum weight (fun s =>
      σ ((channel s).infiniteTimeAdiabaticResponse (_hbar_ne := ⟨hhbar.ne'⟩) (freePropagatorGroup (system s)) hbar
        (gibbsState (system s).hamiltonian β).expectation ω η)) := by
  intro system channel z σ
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
    (β μ q hbar : ℝ) [NeZero hbar] (hhbar : 0 < hbar)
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
      β μ q hbar hhbar (g s) hz (h₀ s)), LinearMap.map_finiteWeightedSum]
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext s
  let system : BoundedFreeSystem Fock := ⟨⟨H s 0, h₀ s⟩, hbar, hhbar⟩
  have hs := isUnit_liouvilleShift system (finiteGibbsData system β) hz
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
    analyticAt_peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q hbar hhbar (g s) hz
      (by simpa only [Complex.ofReal_zero] using (hreal s).self_of_nhds)
  have hg (s : Ω) : AnalyticAt ℂ (G s) 0 :=
    (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse (b s) geometry measured source
      (K s) (ε s) β μ q hbar hβ m (g s) 0).1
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
