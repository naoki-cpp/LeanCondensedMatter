import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.GroupedSourceMoments
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonGibbs
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import LeanCondensedMatter.QuantumTheory.Dynamics.Peierls
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ParticleHoleBubble
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.OneBodyExpectation
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.QuadraticResponse

set_option linter.style.header false

/-!
# Peierls response in fermionic diagram coordinates

The measured and source currents and mixed contact are the one-body
Peierls operators in [Nourafkan–Tremblay, Eqs. (11), (12), (14)](https://arxiv.org/pdf/1807.03852#page=4), lifted in the chosen one-particle basis.
The interaction here is source-independent. The explicit contact is not the zero-frequency
thermal covariance of [Watzenböck et al., Eq. (27)](https://arxiv.org/pdf/2112.02903#page=8).
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase

open AlgebraicFock (occupationDgamma finiteHilbertDgamma_eq_occupationDgamma)

open QuantumTheory QuantumTheory.LinearResponse
open LinearMap (oneParticleMixedDirectionalContact)
open scoped BigOperators

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E] {r : ℕ}

/-- Lift the two directional currents and the mixed source variation in one occupation basis. -/
def peierlsResponseChannel (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hbar q : ℝ) [NeZero hbar] :
    ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)) :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
  ⟨AlgebraicFock.finiteHilbertDgamma b (J measured), AlgebraicFock.finiteHilbertDgamma b (J source),
    AlgebraicFock.finiteHilbertDgamma b (oneParticleMixedDirectionalContact geometry hbar q K measured source)⟩

/-- The configuration-wise normalized Peierls thermal response at fixed
one-body current and contact vertices. The interaction coupling varies while
the one-body vertices remain fixed. -/
def peierlsThermalResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (_hβ : β ≠ 0) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (z : ℂ) : ℂ :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let C := oneParticleMixedDirectionalContact geometry hbar q K measured source
  let energy := fermionEnergy (fun k => ε k - μ)
  let V := Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
  let lift (T : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
    Common.finiteContinuousOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b (AlgebraicFock.dGamma (Site →₀ ℂ) T))
  let A := lift (J K measured)
  let B := lift (J K source)
  let D := lift C
  let ν := 2 * Real.pi * (m : ℝ) / β
  have _hint := Common.intervalIntegrable_analyticConnectedTwoInsertionTrace energy V A B β
    (fun t : ℝ => Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) (by fun_prop) z
  (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
    Common.analyticConnectedTwoInsertionTrace energy V A B β t 0 z) +
    Common.analyticNormalizedOneInsertionTrace energy V D β z

/-- The full Matsubara grid of the interacting Peierls response is the
channel's finite complex-energy function plus the zero-index covariance.
The contact is included in the regular function, not in the covariance. -/
theorem peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : β ≠ 0) (n : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let ν := 2 * Real.pi * (n : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q system.hbar hβ n g lam =
      channel.finiteComplexEnergyResponse system data (Complex.I * (ν : ℂ)) +
        (if n = 0 then (β : ℂ) else 0) *
          (finiteLehmannTableOfEigenbasis system data channel.measured channel.source).zeroModeCovariance := by
  have hdiag : AlgebraicFock.occupationConjugate b
      (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) =
      Finsupp.diagonalOperator (fun c => (fermionEnergy (fun k => ε k - μ) c : ℂ)) := by
    rw [AlgebraicFock.occupationConjugate_dGamma_eq_diagonalOperator b _
      (fun i => ((ε i - μ : ℝ) : ℂ))]
    · simp only [fermionEnergy_eq_sum, Complex.ofReal_sum]
    · intro i
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hK,
        Complex.ofReal_sub, sub_smul]
  rw [hdiag] at hH
  have hint (A B : Common.FiniteContinuousOperator (Occupation Mode)) :=
    Common.intervalIntegrable_analyticConnectedTwoInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
      A B β (fun t : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) *
        (t : ℂ))) (by fun_prop) lam
  dsimp only [peierlsThermalResponse]
  simp only [AlgebraicFock.occupationConjugate_dGamma_eq_occupationDgamma]
  apply Common.integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_complexEnergyResponse_add_zeroMode
    _ _ _ _ _ β hβ n lam system hH data hp
  all_goals exact finiteHilbertDgamma_eq_occupationDgamma b _

/-- For a source-independent interaction and the one-body Peierls vertices,
the positive Matsubara channel response is the connected two-insertion
thermal trace plus the normalized one-insertion contact. The one-particle
basis can be chosen configuration by configuration; the interacting
Hamiltonian and the Gibbs eigenbasis must match in these coordinates. -/
theorem integral_peierlsThermalTrace_eq_channelResponse
    {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let ν := 2 * Real.pi * (n : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q system.hbar hβ.ne' n g lam =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) 0 (ν / system.hbar)
        (adiabaticIntegrable_of_bounded_pos system _ _ _ 0 _
          (div_pos (show 0 < ν by dsimp only [ν]; positivity) system.hbar_pos)).lag := by
  let _ := Fintype.ofFinite ι
  dsimp only
  rw [peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
    b geometry measured source K ε β μ q hβ.ne' n g lam system hK hH data hp,
    ite_eq_right hn.ne', zero_mul, add_zero]
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hν : 0 < ν := by unfold ν; positivity
  rw [ResponseChannel.infiniteTimeAdiabaticResponse_eq_finiteComplexEnergyResponse
    _ system data 0 (ν / system.hbar) (div_pos hν system.hbar_pos),
    Complex.ofReal_zero, mul_zero, zero_add, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ system.hbar_pos.ne']

/-- At a positive bosonic Matsubara mode, the linked-cluster thermal Peierls response
is the actual finite-window causal response plus the exact shifted causal tail.
The tail evolves only the measured current and has no contact. The mixed contact
belongs to the finite window, and no static covariance is present at this mode.
This is a fixed-rate identity, not analytic continuation from discrete data or
a statement about separately differentiating the two real-time terms. -/
theorem finiteTime_peierlsResponse_add_shiftedTail_eq_peierlsThermalResponse
    {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m)
    {T : ℝ} (hT : 0 ≤ T) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let U := freePropagatorGroup system
    let η := (2 * Real.pi * (n : ℝ) / β) / system.hbar
    let state := (eigenbasisDensityOperator system data).expectation
    channel.finiteTimeAdiabaticResponse U system.hbar state 0 η T
        (intervalIntegrable_finiteTimeRetardedIntegrand system state _ _ 0 η T hT) +
      adiabaticFrequencyPhase 0 η T *
        ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.fixed (heisenbergEvolution U T channel.measured) channel.source)
          U system.hbar state 0 η
          (adiabaticIntegrable_of_bounded_pos system _ _ _ 0 η
            (by dsimp only [η]; exact div_pos (by positivity) system.hbar_pos)).lag =
      peierlsThermalResponse b geometry measured source K ε β μ q system.hbar hβ.ne' n g lam := by
  intro channel U η state
  have hη : 0 < η := by
    dsimp only [η]
    exact div_pos (by positivity) system.hbar_pos
  exact (channel.finiteTimeAdiabaticResponse_add_shiftedTail system state
    (isStationary_eigenbasisDensityOperator system data) 0 η hη hT).trans
    (integral_peierlsThermalTrace_eq_channelResponse b geometry measured source K ε β μ q hβ n hn
      g lam system hK hH data hp).symm

/-- Every coupling Taylor coefficient of the Peierls thermal response is
the integrated connected diagram coefficient plus the normalized contact
coefficient. The current and contact vertices are fixed as coupling varies;
the identity with the channel response holds at compatible Gibbs systems
by `integral_peierlsThermalTrace_eq_channelResponse`. -/
theorem analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (n : ℕ) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let C := oneParticleMixedDirectionalContact geometry (hbar : ℂ) (q : ℂ) K measured source
    let a := fun i j => b.repr (J K measured (b j)) i
    let c := fun i j => b.repr (J K source (b j)) i
    let d := fun i j => b.repr (C (b j)) i
    let w := fun t : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
    have hw : Continuous w := by dsimp [w]; fun_prop
    have _hc := intervalIntegrable_weightedGroupedSourceCumulantSeries_pair ε β μ hβ.le g a c w hw n
    AnalyticAt ℂ (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g)) =
      (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
        (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => a p.1.1 p.1.2 * c p.2.1 p.2.2))) +
      PowerSeries.coeff n (normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
        creationAnnihilationSourceLabels (fun _ => 0) (fun p => d p.1 p.2)) := by
  intro J C a c d w hw hc
  let energy := fermionEnergy (fun k => ε k - μ)
  let V := Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
  let A := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma a)
  let B := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma c)
  let D := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma d)
  have hint := Common.intervalIntegrable_analyticConnectedTwoInsertionTrace energy V A B β w hw
  let f := fun z : ℂ => ∫ t in (0 : ℝ)..β, w t *
    Common.analyticConnectedTwoInsertionTrace energy V A B β t 0 z
  let h := Common.analyticNormalizedOneInsertionTrace energy V D β
  unfold peierlsThermalResponse
  simp only [AlgebraicFock.occupationConjugate_dGamma_eq_occupationDgamma]
  change AnalyticAt ℂ (f + h) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries (f + h)) =
    (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
      (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => a p.1.1 p.1.2 * c p.2.1 p.2.2))) +
    PowerSeries.coeff n (normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
      creationAnnihilationSourceLabels (fun _ => 0) (fun p => d p.1 p.2))
  have hf : AnalyticAt ℂ f 0 :=
    (Common.analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace
      energy V A B hβ.le w hw n).1
  have hh := hasFPowerSeriesAt_normalizedWeightedSourceDysonSeries_single ε β μ hβ.le g d
  refine ⟨hf.add hh.analyticAt, ?_⟩
  rw [PowerSeries.taylorSeries_add hf hh.analyticAt, map_add]
  exact congrArg₂ (· + ·)
    (coeff_taylorSeries_integral_eq_weightedGroupedSourceCumulantSeries_pair
      ε β μ hβ.le g a c w hw n)
    (congrArg (fun S : PowerSeries ℂ => PowerSeries.coeff n S)
      (PowerSeries.hasFPowerSeriesAt_coeff_iff.mp hh).2)

/-- The Peierls response defines an analytic germ for a positive inverse temperature. -/
theorem analyticAt_peierlsThermalResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) :
    AnalyticAt ℂ (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g) 0 := by
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  have hi := intervalIntegrable_weightedGroupedSourceCumulantSeries_pair ε β μ hβ.le g
    (fun i j => b.repr (J K measured (b j)) i) (fun i j => b.repr (J K source (b j)) i)
    (fun t : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ)))
    (by fun_prop) 0
  exact (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse b geometry measured source
    K ε β μ q hbar hβ m g 0).1

open Classical in
/-- The finite Peierls coefficient selects original Wick amplitudes by
connectivity of the graph with the two current groups identified internally.
The normalized contact expectation stays separate; no DC or infinite-volume
limit is taken. -/
theorem coeff_taylorSeries_peierlsThermalResponse_eq_sum_preconnected
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (n : ℕ) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let C := oneParticleMixedDirectionalContact geometry (hbar : ℂ) (q : ℂ) K measured source
    let a := fun i j => b.repr (J K measured (b j)) i
    let c := fun i j => b.repr (J K source (b j)) i
    let d := fun i j => b.repr (C (b j)) i
    let w := fun t : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
    have hw : Continuous w := by dsimp [w]; fun_prop
    have hc := intervalIntegrable_weightedGroupedSourceCumulantSeries_pair ε β μ hβ.le g a c w hw n
    let preconnected := fun t : ℝ =>
      ∑ p : (Mode × Mode) × (Mode × Mode), (a p.1.1 p.1.2 * c p.2.1 p.2.2) *
        ∑ D : VacuumFreeFixedWickDiagram Mode r 2 n (pairedObservableExternalLabels p),
          if (D.1.1.vertexGraph.map (Sum.map Common.pairedExternalOwner id)).Preconnected then
            D.1.1.dysonAmplitude (fun i => ε i - μ) β g (Common.pairedExternalTimes t 0)
          else 0
    have _hpre : IntervalIntegrable (fun t => w t * preconnected t) MeasureTheory.volume 0 β := by
      refine hc.congr ?_
      intro t _
      exact congrArg (fun z : ℂ => w t * z)
        (coeff_weightedGroupedSourceCumulantSeries_pair_eq_sum_preconnected
          (fun i => ε i - μ) β t 0 hβ.le g a c n)
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g)) =
      (∫ t in (0 : ℝ)..β, w t * preconnected t) +
      PowerSeries.coeff n (normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
        creationAnnihilationSourceLabels (fun _ => 0) (fun p => d p.1 p.2)) := by
  intro J C a c d w hw hc preconnected hpre
  rw [(analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
      b geometry measured source K ε β μ q hbar hβ m g n).2]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (fun z : ℂ => w t * z)
    (coeff_weightedGroupedSourceCumulantSeries_pair_eq_sum_preconnected
      (fun i => ε i - μ) β t 0 hβ.le g a c n)

/-- The zero-coupling one-particle evaluation table for the same Peierls
vertices, including the Fermi-occupation contact expectation. -/
def freePeierlsConductivityTable
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] : QuantumTheory.Transport.FiniteConductivityTable Mode :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let C := oneParticleMixedDirectionalContact geometry (hbar : ℂ) (q : ℂ) K measured source
  ⟨{ energy := ε
     probability := Common.thermalOccupation .fermion (fun i => ε i - μ) β
     matrixA := fun i j => b.repr (J K measured (b j)) i
     matrixB := fun i j => b.repr (J K source (b j)) i },
    ∑ i, b.repr (C (b i)) i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)⟩

/-- The zeroth coupling response, on the entire Matsubara grid, is the
one-particle Lehmann function plus the occupation-weighted contact and the
free equal-energy covariance at zero index. The latter is a particle-hole
covariance, not the covariance of a normalized one-particle state. -/
theorem peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    let ν := 2 * Real.pi * (m : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g 0 =
      finiteLehmannTableComplexEnergyResponse T.lehmann (Complex.I * (ν : ℂ)) +
        T.contact + (if m = 0 then (β : ℂ) else 0) *
          freeBilinearZeroModeCovariance ε β μ T.lehmann.matrixA T.lehmann.matrixB := by
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let a := fun i j => b.repr (J K measured (b j)) i
  let c := fun i j => b.repr (J K source (b j)) i
  let d := fun i j => b.repr (oneParticleMixedDirectionalContact geometry hbar q K measured source (b j)) i
  let ν := 2 * Real.pi * (m : ℝ) / β
  let w := fun t : ℝ => Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hc := intervalIntegrable_weightedGroupedSourceCumulantSeries_pair ε β μ hβ.le g a c w hw 0
  have hconst : IntervalIntegrable (fun t => w t *
      PowerSeries.constantCoeff (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => a p.1.1 p.1.2 * c p.2.1 p.2.2))) MeasureTheory.volume 0 β := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  have hcorr : IntervalIntegrable (fun t => w t * connectedCorrelation
      (Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β)
      (imaginaryTimeEvolve ε t (occupationDgamma a)) (imaginaryTimeEvolve ε 0 (occupationDgamma c)))
      MeasureTheory.volume 0 β := by
    refine hconst.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hβ.le] at ht
    dsimp only
    rw [constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs ε β μ t 0 hβ.le g a c,
      ite_eq_right (not_lt_of_ge ht.1.le)]
    rfl
  have h := (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
    b geometry measured source K ε β μ q hbar hβ m g 0).2
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_taylorSeries] at h
  dsimp only at h ⊢
  rw [h]
  rw [constantCoeff_normalizedWeightedSourceDysonSeries_single_eq_gibbs ε β μ 0 g d,
    imaginaryTimeEvolve_zero, finiteGibbsExpectation_occupationDgamma]
  have hb : (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      PowerSeries.constantCoeff (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => a p.1.1 p.1.2 * c p.2.1 p.2.2))) =
      (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
        connectedCorrelation
          (Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β)
          (imaginaryTimeEvolve ε t (occupationDgamma a)) (imaginaryTimeEvolve ε 0 (occupationDgamma c))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hβ.le] at ht
    dsimp only
    rw [constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs ε β μ t 0 hβ.le g a c,
      ite_eq_right (not_lt_of_ge ht.1)]
    rfl
  change (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      PowerSeries.constantCoeff (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => a p.1.1 p.1.2 * c p.2.1 p.2.2))) +
        (∑ i, d i i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)) = _
  rw [hb, integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode
    ε β μ ν (exp_bosonicMatsubaraEnergy_mul_beta β hβ.ne' m) a c]
  have hn : ν = 0 ↔ m = 0 := by simp [ν, div_eq_zero_iff, Real.pi_ne_zero, hβ.ne']
  rw [show (if ν = 0 then (β : ℂ) else 0) = (if m = 0 then (β : ℂ) else 0) by simp [hn]]
  dsimp only [freePeierlsConductivityTable]
  change _ + _ + _ = _
  abel

/-- At positive Matsubara energy the zero-coupling Peierls response,
after the canonical finite-volume electric-field normalization, is
the ordinary one-particle conductivity table. No Ward subtraction or
zero-rate limit is imposed. -/
theorem finiteVolumeConductivity_peierlsThermalResponse_zero_eq_finiteTable
    (volume : QuantumTheory.Transport.PositiveVolume)
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (hhbar : 0 < hbar)
    (m : ℤ) (hm : 0 < m) (g : Common.NumberConservingVertexLabel Mode r → ℂ) :
    let ν := 2 * Real.pi * (m : ℝ) / β
    have hrate : (0 : ℝ) ≠ 0 ∨ ν / hbar ≠ 0 := Or.inr (by dsimp only [ν]; positivity)
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume 0 (ν / hbar) hrate
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g 0) =
      QuantumTheory.Transport.finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) 0 (ν / hbar) hrate
        (freePeierlsConductivityTable b geometry measured source K ε β μ q hbar) := by
  dsimp only
  rw [peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode
    b geometry measured source K ε β μ q hbar hβ m g,
    ite_eq_right hm.ne', zero_mul, add_zero,
    QuantumTheory.Transport.finiteConductivityTableValue,
    finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hhbar.ne',
    Complex.ofReal_zero, mul_zero, zero_add, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ hhbar.ne']


omit [LinearOrder Mode] [Fintype Mode] in
/-- In a hopping eigenbasis, an exact-difference Peierls current entry
is proportional to the corresponding energy gap, also across degeneracies. -/
theorem peierlsCurrent_energy_entry
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E) (d : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Mode → ℝ) (hbar q : ℝ) [NeZero hbar]
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) (i j : Mode) :
    b.repr (LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K d (b j)) i =
      PeierlsPhase.peierlsCoupling hbar q * ((ε i : ℂ) - ε j) *
        b.repr (SiteGeometry.directionalPosition geometry d (b j)) i := by
  classical
  let X := SiteGeometry.directionalPosition geometry d
  let c := PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ)
  have hk : (b.coord i).comp K = (ε i : ℂ) • b.coord i := by
    apply b.ext
    intro k
    by_cases h : k = i
    · subst k
      simp [LinearMap.comp_apply, hK]
    · simp [LinearMap.comp_apply, hK, Module.Basis.coord_apply, Module.Basis.repr_self, Ne.symm h]
  have hv : b.repr (K (X (b j))) i = (ε i : ℂ) * b.repr (X (b j)) i :=
    DFunLike.congr_fun hk (X (b j))
  change b.repr (c • (K (X (b j)) - X (K (b j)))) i = _
  rw [map_smul, Finsupp.smul_apply, map_sub, Finsupp.sub_apply, hv, hK, map_smul, map_smul,
    Finsupp.smul_apply]
  change c * (_ - _) = c * _ * b.repr (X (b j)) i
  ring

omit [LinearOrder Mode] in
/-- For a finite hopping eigenbasis and an exact-difference uniform Peierls source, the
one-body Fermi table cancels its actual mixed contact, also for distinct directions.
This is the bounded-displacement static sum rule (compare the different momentum limit in
[Benfatto et al., Eq. (2.20)](https://arxiv.org/pdf/cond-mat/0407443#page=6)),
not the zero Matsubara covariance or a thermodynamic conductivity limit. -/
theorem freePeierlsConductivityTable_static_add_contact
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0) (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    finiteLehmannTableResponse hbar (hscale := ⟨hhbar⟩) 0 0 T.lehmann + T.contact = 0 := by
  classical
  intro T
  let M := LinearMap.toMatrixAlgEquiv b
  let c := PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ)
  let X := SiteGeometry.directionalPosition geometry measured
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let B := J K source
  let n := Common.thermalOccupation .fermion (fun j => ε j - μ) β
  have hA := peierlsCurrent_energy_entry b geometry measured K ε hbar q hK
  have hC (i : Mode) : b.repr
      (oneParticleMixedDirectionalContact geometry hbar q K measured source (b i)) i =
      c * ((M X * M B) i i - (M B * M X) i i) := by
    rw [← LinearMap.toMatrixAlgEquiv_apply b (oneParticleMixedDirectionalContact geometry hbar q K measured source) i i]
    change M (c • ((-B) * X - X * (-B))) i i = _
    rw [map_smul, map_sub, map_mul, map_mul, map_neg, neg_mul, mul_neg, sub_neg_eq_add]
    simp [add_comm, sub_eq_add_neg]
  have hpair (i j : Mode) :
      Complex.simplePoleFinitePart (T.lehmann.transitionNumerator i j) ((ε i : ℂ) - ε j) =
        ((n j : ℂ) - n i) * c * M X i j * M B j i := by
    change Complex.simplePoleFinitePart (((n j - n i : ℝ) : ℂ) * b.repr (J K measured (b j)) i *
      b.repr (B (b i)) j) ((ε i : ℂ) - ε j) = _
    rw [show M B j i = b.repr (B (b i)) j from LinearMap.toMatrixAlgEquiv_apply ..,
      show M X i j = b.repr (X (b j)) i from LinearMap.toMatrixAlgEquiv_apply ..]
    by_cases h : ε i = ε j
    · have h' : n i = n j :=
        congrArg (fun x : ℝ => Common.thermalOccupation .fermion id β x) (congrArg (· - μ) h)
      simp [h']
    · have hd := sub_ne_zero.mpr (Complex.ofReal_injective.ne h)
      rw [Complex.simplePoleFinitePart_eq_div _ _ hd, hA]
      push_cast
      field_simp [sub_ne_zero.mpr (Complex.ofReal_injective.ne h)]
      ring
  rw [finiteLehmannTableResponse_eq_regularStatic hbar T.lehmann hhbar]
  unfold FiniteLehmannTable.regularStatic
  change (∑ p : Mode × Mode, Complex.simplePoleFinitePart (T.lehmann.transitionNumerator p.1 p.2)
      ((ε p.1 - ε p.2 : ℝ) : ℂ)) + ∑ i, b.repr
        (oneParticleMixedDirectionalContact geometry hbar q K measured source (b i)) i * (n i : ℂ) = 0
  simp only [Complex.ofReal_sub, hpair, hC]
  have htrace := Matrix.sum_weight_sub_mul_eq_sum_diagonal_reverseCommutator (fun i => (n i : ℂ) * c) (M X) (M B)
  simp only [← sub_mul] at htrace
  rw [htrace, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => by ring

private def peierlsEnergyCoordinates (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (X : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode :=
  Common.finiteHilbertOperatorAlgEquiv (b.repr.conjAlgEquiv ℂ X)

omit [LinearOrder Mode] [Fintype Mode] in
private theorem peierlsConjugate_basisState (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (X : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (j : Mode) :
    b.repr.conjAlgEquiv ℂ X (Common.basisState j) = b.repr (X (b j)) := by
  change b.repr (X (b.repr.symm (Finsupp.single j 1))) = _
  rw [b.repr_symm_single_one]

omit [LinearOrder Mode] in
private theorem inner_peierlsEnergyCoordinates (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (X : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (i j : Mode) :
    inner ℂ (Common.finiteHilbertBasisState i)
        (peierlsEnergyCoordinates b X (Common.finiteHilbertBasisState j)) =
      b.repr (X (b j)) i := by
  rw [peierlsEnergyCoordinates, Common.inner_finiteHilbertOperator_basisState]
  exact congrArg (fun v : Mode →₀ ℂ => v i) (peierlsConjugate_basisState b X j)

private theorem finiteSecondQuantization_peierlsEnergyCoordinates
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (X : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    AlgebraicFock.finiteSecondQuantization (peierlsEnergyCoordinates b X) =
      AlgebraicFock.finiteHilbertDgamma b X := by
  rw [peierlsEnergyCoordinates, AlgebraicFock.finiteSecondQuantization_ofAlgebraic]
  change AlgebraicFock.finiteHilbertDgamma Finsupp.basisSingleOne (b.repr.conjAlgEquiv ℂ X) = _
  rw [finiteHilbertDgamma_eq_occupationDgamma Finsupp.basisSingleOne _,
    finiteHilbertDgamma_eq_occupationDgamma b _]
  congr 2

omit [LinearOrder Mode] in
private theorem peierlsEnergyCoordinates_apply_basis_of_eigenvalue
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Mode → ℝ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) (i : Mode) :
    peierlsEnergyCoordinates b K (Common.finiteHilbertBasisState i) =
      (ε i : ℂ) • Common.finiteHilbertBasisState i := by
  rw [peierlsEnergyCoordinates, Common.finiteHilbertOperator_basisState]
  change Common.finiteHilbertFockEquiv (b.repr.conjAlgEquiv ℂ K (Common.basisState i)) = _
  rw [peierlsConjugate_basisState, hK, map_smul, b.repr_self, map_smul]
  exact congrArg ((ε i : ℂ) • ·) (Common.finiteHilbertFockEquiv_basisState i)

private theorem finiteSecondQuantization_peierlsResponseChannel
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hbar q : ℝ) [NeZero hbar] :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
    let C := oneParticleMixedDirectionalContact geometry hbar q K measured source
    (⟨AlgebraicFock.finiteSecondQuantization (peierlsEnergyCoordinates b (J measured)),
      AlgebraicFock.finiteSecondQuantization (peierlsEnergyCoordinates b (J source)),
      AlgebraicFock.finiteSecondQuantization (peierlsEnergyCoordinates b C)⟩ :
        ResponseChannel (Common.FiniteHilbertFock (Occupation Mode))) =
      peierlsResponseChannel b geometry measured source K hbar q := by
  intro J C
  simp only [finiteSecondQuantization_peierlsEnergyCoordinates]
  rfl

omit [LinearOrder Mode] in
private theorem freePeierlsConductivityTable_eq_quadraticCoordinates
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
    let C := oneParticleMixedDirectionalContact geometry hbar q K measured source
    let U := peierlsEnergyCoordinates b
    let f := Common.thermalOccupation .fermion (fun i => ε i - μ) β
    (⟨oneBodyLehmannTable ε f (U (J measured)) (U (J source)),
      ∑ i, inner ℂ (Common.finiteHilbertBasisState i)
        (U C (Common.finiteHilbertBasisState i)) * (f i : ℂ)⟩ :
        QuantumTheory.Transport.FiniteConductivityTable Mode) =
      freePeierlsConductivityTable b geometry measured source K ε β μ q hbar := by
  intro J C U f
  refine congrArg₂ QuantumTheory.Transport.FiniteConductivityTable.mk ?_ ?_
  · exact congrArg₂ (fun a c : Mode → Mode → ℂ => (⟨ε, f, a, c⟩ : FiniteLehmannTable Mode))
      (funext fun i => funext fun j => inner_peierlsEnergyCoordinates b (J measured) i j)
      (funext fun i => funext fun j => inner_peierlsEnergyCoordinates b (J source) i j)
  · exact Finset.sum_congr rfl fun i _ => congrArg (· * (f i : ℂ))
      (inner_peierlsEnergyCoordinates b C i i)

/-- At zero interaction coupling the physical, real-frequency Peierls channel and
the thermal diagram endpoint use the very same one-particle table. The hopping
and both Fock and one-body Hamiltonians are identified in the chosen energy
coordinates. The contact is the mixed Peierls variation, not a Ward assumption.
Only positive switching is used; the assertion is not coefficientwise analytic
continuation. -/
theorem finiteVolumeConductivity_freePeierlsChannel_eq_finiteTable
    (vol : QuantumTheory.Transport.PositiveVolume)
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q ω η : ℝ) (hη : 0 < η)
    (one : BoundedFreeSystem (EuclideanSpace ℂ Mode))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hOne : one.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv (b.repr.conjAlgEquiv ℂ K))
    (hMany : many.hamiltonian.1 = AlgebraicFock.finiteHilbertDgamma b K)
    (hh : many.hbar = one.hbar) :
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential vol ω η (Or.inr hη.ne')
      ((peierlsResponseChannel b geometry measured source K one.hbar q).infiniteTimeAdiabaticResponse
        (freePropagatorGroup many) many.hbar (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag) =
    QuantumTheory.Transport.finiteConductivityTableValue vol one.hbar ω η (Or.inr hη.ne')
      (freePeierlsConductivityTable b geometry measured source K ε β μ q one.hbar) := by
  let U := peierlsEnergyCoordinates b
  let J := LinearMap.oneParticleDirectionalCurrent geometry (one.hbar : ℂ) (q : ℂ) K
  let C := oneParticleMixedDirectionalContact geometry one.hbar q K measured source
  have hH : many.hamiltonian.1 = AlgebraicFock.finiteSecondQuantization one.hamiltonian.1 :=
    hMany.trans (by rw [hOne]; exact (finiteSecondQuantization_peierlsEnergyCoordinates b K).symm)
  have hdiag (i : Mode) : one.hamiltonian.1 (Common.finiteHilbertBasisState i) =
      (ε i : ℂ) • Common.finiteHilbertBasisState i := by
    rw [hOne]
    exact peierlsEnergyCoordinates_apply_basis_of_eigenvalue b K ε hK i
  have h := finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable vol one many
    hH hh ε hdiag β μ (U (J measured)) (U (J source)) (U C) ω η hη
  rw [finiteSecondQuantization_peierlsResponseChannel b geometry measured source K one.hbar q] at h
  exact h.trans (congrArg (QuantumTheory.Transport.finiteConductivityTableValue vol one.hbar ω η (Or.inr hη.ne'))
    (freePeierlsConductivityTable_eq_quadraticCoordinates b geometry measured source K ε β μ q one.hbar))

open Filter QuantumTheory.Transport in
open scoped Topology in
/-- The finite weighted sum of actual Peierls channels at zero interaction coupling
matches the weighted sum of ordinary total one-particle Bastin traces in the limit
of independently vanishing positive switching and resolvent widths. With probability
weights this is a quenched comparison. The Peierls gap factor and
the mixed source derivative discharge the equal-energy and static-contact
conditions; no cancellation across samples, equality at nonzero width, or
thermodynamic limit is needed. The integration window contains the stated
isolated spectral neighborhoods, and retains the full Bastin trace. -/
theorem tendsto_finiteWeightedSum_freePeierlsConductivity_sub_bastin
    {Ω α : Type*} [Fintype Ω] (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓpos : ∀ x, 0 < Γ x) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (w : Ω → ℝ) (β μ q lower upper radius : ℝ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Ω → Mode → ℝ)
    (one : Ω → BoundedFreeSystem (EuclideanSpace ℂ Mode))
    (many : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ s i, K s (b s i) = (ε s i : ℂ) • b s i)
    (hOne : ∀ s, (one s).hamiltonian.1 =
      Common.finiteHilbertOperatorAlgEquiv ((b s).repr.conjAlgEquiv ℂ (K s)))
    (hMany : ∀ s, (many s).hamiltonian.1 = AlgebraicFock.finiteHilbertDgamma (b s) (K s))
    (hh : ∀ s, (many s).hbar = (one s).hbar)
    (hr : 0 < radius) (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, lower ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ upper) :
    let j (s : Ω) (d : E →ₗ[ℝ] ℝ) := Common.finiteHilbertOperatorAlgEquiv
      ((b s).repr.conjAlgEquiv ℂ (LinearMap.oneParticleDirectionalCurrent
        geometry ((one s).hbar : ℂ) (q : ℂ) (K s) d))
    Tendsto (fun x => ∑ s, w s *
      ((finiteVolumeConductivityFromVectorPotential vol 0 (η x) (Or.inr (hpos x).ne')
        (ResponseChannel.infiniteTimeAdiabaticResponse
          (peierlsResponseChannel (b s) geometry measured source (K s) (one s).hbar q)
          (freePropagatorGroup (many s)) (many s).hbar
          (finiteGrandCanonicalGibbsDensityOperator (ε s) β μ).expectation 0 (η x)
          (adiabaticIntegrable_of_bounded_pos (many s) _ _ _ 0 (η x) (hpos x)).lag)).re -
        bastinStredaTraceConductivityPrefactor (one s).hbar / vol.volume *
          (regularizedTracedBastinEnergyIntegral (one s).hamiltonian.1
            (j s measured) (j s source) (Γ x) lower upper
            (fun u => (Common.thermalOccupation .fermion (fun v : ℝ => v - μ) β u : ℂ))
            (one s).hamiltonian.2 (hΓpos x) (intervalIntegrable_fermiWeight β μ lower upper)).re))
      L (nhds 0) := by
  intro j
  let c (s : Ω) := peierlsEnergyCoordinates (b s)
    (oneParticleMixedDirectionalContact geometry (one s).hbar q (K s) measured source)
  have hd (s : Ω) : (many s).hamiltonian.1 =
      AlgebraicFock.finiteSecondQuantization (one s).hamiltonian.1 :=
    (hMany s).trans (by rw [hOne]; exact
      (finiteSecondQuantization_peierlsEnergyCoordinates (b s) (K s)).symm)
  have he (s : Ω) (i : Mode) :
      (one s).hamiltonian.1 (Common.finiteHilbertBasisState i) =
        (ε s i : ℂ) • Common.finiteHilbertBasisState i := by
    rw [hOne]
    exact peierlsEnergyCoordinates_apply_basis_of_eigenvalue (b s) (K s) (ε s) (hK s) i
  have hblock (s : Ω) (i j₀ : Mode) (hg : ε s i = ε s j₀) :
      inner ℂ (Common.finiteHilbertBasisState i)
        (j s measured (Common.finiteHilbertBasisState j₀)) = 0 := by
    rw [show j s measured = peierlsEnergyCoordinates (b s)
      (LinearMap.oneParticleDirectionalCurrent geometry ((one s).hbar : ℂ) (q : ℂ)
        (K s) measured) from rfl, inner_peierlsEnergyCoordinates,
      peierlsCurrent_energy_entry (b s) geometry measured (K s) (ε s) (one s).hbar q (hK s), hg]
    simp
  have hstatic (s : Ω) :
      let f := Common.thermalOccupation .fermion (fun i => ε s i - μ) β
      finiteLehmannTableResponse (one s).hbar 0 0
          (oneBodyLehmannTable (ε s) f (j s measured) (j s source)) +
        ∑ i, inner ℂ (Common.finiteHilbertBasisState i)
          (c s (Common.finiteHilbertBasisState i)) * (f i : ℂ) = 0 := by
    have h := freePeierlsConductivityTable_static_add_contact (b s) geometry measured source
      (K s) (ε s) β μ q (one s).hbar (one s).hbar_pos.ne' (hK s)
    dsimp only at h ⊢
    rw [← freePeierlsConductivityTable_eq_quadraticCoordinates (b s) geometry measured source
      (K s) (ε s) β μ q (one s).hbar] at h
    exact h
  have h := tendsto_finiteWeightedSum_quadraticConductivity_sub_bastin L η Γ hpos hη hΓpos hΓ vol w β μ lower
    upper radius one many hd hh ε he (fun s => j s measured) (fun s => j s source) c
    hblock hr hgap hl hu hstatic
  simpa only [show ∀ s d, j s d = peierlsEnergyCoordinates (b s)
    (LinearMap.oneParticleDirectionalCurrent geometry ((one s).hbar : ℂ) (q : ℂ) (K s) d) from
      fun _ _ => rfl, c, finiteSecondQuantization_peierlsResponseChannel] using h

open scoped Topology in
open Filter in
/-- For exact site-coordinate differences the physical, quadratic Fock conductivity has
zero real DC response when the finite system is fixed *before* removing the switching.
No uniform-in-volume control follows from this result. -/
theorem tendsto_freePeierlsConductivity_re_zero
    (vol : QuantumTheory.Transport.PositiveVolume)
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Mode → ℝ) (β μ q : ℝ)
    (one : BoundedFreeSystem (EuclideanSpace ℂ Mode))
    (many : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hOne : one.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv (b.repr.conjAlgEquiv ℂ K))
    (hMany : many.hamiltonian.1 = AlgebraicFock.finiteHilbertDgamma b K)
    (hh : many.hbar = one.hbar) :
    Filter.Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential vol 0 η.1 (Or.inr (ne_of_gt η.2))
        ((peierlsResponseChannel b geometry measured source K one.hbar q).infiniteTimeAdiabaticResponse
          (freePropagatorGroup many) many.hbar
          (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation 0 η.1
          (adiabaticIntegrable_of_bounded_pos many _ _ _ 0 η.1 η.2).lag)).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0) := by
  classical
  let T := freePeierlsConductivityTable b geometry measured source K ε β μ q one.hbar
  have hres := T.lehmann.residueAt_zero_of_equalEnergy (fun _ _ h =>
    congrArg (Common.thermalOccupation .fermion (fun e : ℝ => e - μ) β) h)
  have ht := QuantumTheory.Transport.tendsto_finiteConductivityTableValue_re_zero_rate vol one.hbar T
    one.hbar_pos hres
    (freePeierlsConductivityTable_static_add_contact b geometry measured source K ε β μ q one.hbar one.hbar_pos.ne' hK)
  let M := LinearMap.toMatrixAlgEquiv b
  let P (d : E →ₗ[ℝ] ℝ) := M (SiteGeometry.directionalPosition geometry d)
  let s : ℂ := (q : ℂ) / one.hbar
  have hc : P measured * P source = P source * P measured := by
    let u (d : E →ₗ[ℝ] ℝ) : Site → ℂ := fun x => d (geometry x)
    have hp : Finsupp.diagonalOperator (u measured) * Finsupp.diagonalOperator (u source) =
        Finsupp.diagonalOperator (u source) * Finsupp.diagonalOperator (u measured) := by
      rw [← map_mul Finsupp.diagonalOperator, ← map_mul Finsupp.diagonalOperator, mul_comm]
    have hd (d : E →ₗ[ℝ] ℝ) :
        SiteGeometry.directionalPosition geometry d = Finsupp.diagonalOperator (u d) := by
      ext1 v
      ext x
      rfl
    simpa only [P, hd, map_mul] using congrArg M hp
  have hscale : (s • P measured) * (s • P source) = (s • P source) * (s • P measured) := by
    simp only [smul_mul_assoc, mul_smul_comm, hc]
  let f (e : ℝ) := Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β e
  have hm (d : E →ₗ[ℝ] ℝ) (i j : Mode) :
      b.repr (LinearMap.oneParticleDirectionalCurrent geometry (one.hbar : ℂ) (q : ℂ) K d (b j)) i =
        Complex.I * ((ε i - ε j : ℝ) : ℂ) * (s • P d) i j := by
    rw [peierlsCurrent_energy_entry b geometry d K ε one.hbar q hK, Complex.ofReal_sub]
    change _ = Complex.I * _ * (s * M _ i j)
    dsimp only [M]
    rw [LinearMap.toMatrixAlgEquiv_apply]
    dsimp [s, PeierlsPhase.peierlsCoupling]
    ring
  have hzero := QuantumTheory.Transport.finiteLehmannDCSpectralCoefficient_commuting_positions
    vol one.hbar ε f (s • P measured) (s • P source) hscale
  change Filter.Tendsto _ _ (nhds (QuantumTheory.Transport.finiteLehmannDCSpectralCoefficient vol one.hbar
    ⟨ε, fun i => f (ε i), _, _⟩)) at ht
  simp_rw [hm] at ht
  rw [hzero] at ht
  refine ht.congr' (Eventually.of_forall fun η => ?_)
  exact congrArg Complex.re (finiteVolumeConductivity_freePeierlsChannel_eq_finiteTable
    vol b geometry measured source K ε β μ q 0 η.1 η.2 one many hK hOne hMany hh).symm

/-- At every coupling order, the Taylor coefficient of the finite quenched
Peierls response is the weighted sum of the integrated connected diagram
coefficient and the normalized contact coefficient at each configuration.
No ensemble-averaged partition denominator is introduced. -/
theorem coeff_taylorSeries_finiteWeightedSum_peierlsThermalResponse
    {Ω : Type*} [Fintype Ω] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ) (n : ℕ) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let a := fun ω i j => (b ω).repr (J (K ω) measured (b ω j)) i
    let c := fun ω i j => (b ω).repr (J (K ω) source (b ω j)) i
    let d := fun ω i j => (b ω).repr (oneParticleMixedDirectionalContact geometry hbar q (K ω) measured source (b ω j)) i
    let w := fun t : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
    have hw : Continuous w := by dsimp [w]; fun_prop
    have _hc (ω : Ω) := intervalIntegrable_weightedGroupedSourceCumulantSeries_pair
      (ε ω) β μ hβ.le (g ω) (a ω) (c ω) w hw n
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
      LinearMap.finiteWeightedSum weight (fun ω =>
        peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar hβ.ne' m (g ω) z))) =
      LinearMap.finiteWeightedSum weight (fun ω =>
        (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
          (weightedGroupedSourceCumulantSeries (E := 2) (fun m => (ε ω) m - μ) β (g ω)
            pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
            (fun p => (a ω) p.1.1 p.1.2 * (c ω) p.2.1 p.2.2))) +
        PowerSeries.coeff n (normalizedWeightedSourceDysonSeries (E := 1) (ε ω) β μ (g ω)
          creationAnnihilationSourceLabels (fun _ => 0) (fun p => d ω p.1 p.2))) := by
  intro J a c d w hw hc
  let F (ω : Ω) := peierlsThermalResponse (b ω) geometry measured source
    (K ω) (ε ω) β μ q hbar hβ.ne' m (g ω)
  have h (ω : Ω) := analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
    (b ω) geometry measured source (K ω) (ε ω) β μ q hbar hβ m (g ω) n
  change PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
    LinearMap.finiteWeightedSum weight (fun ω => F ω z))) = _
  rw [PowerSeries.taylorSeries_finiteWeightedSum weight F (fun ω => (h ω).1),
    LinearMap.map_finiteWeightedSum]
  exact congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
    (funext fun ω => (h ω).2)

/-- The quenched Peierls response on the complete Matsubara grid has a
configuration-wise regular spectral part and a separately averaged static
covariance, with the same normalized contact at each configuration. -/
theorem finiteWeightedSum_peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
    {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : β ≠ 0) (n : ℤ)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hhbar : ∀ ω, (system ω).hbar = hbar)
    (hK : ∀ ω i, K ω (b ω i) = (ε ω i : ℂ) • b ω i)
    (hH : ∀ ω, (system ω).hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (b ω)
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K ω - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg (g ω)))
    (data : ∀ ω, EnergyEigenbasisLehmannData (system ω) ι)
    (hp : ∀ ω m, (data ω).probability m = eigenbasisGibbsProbability (data ω).energy β m) :
    let channel := fun ω => peierlsResponseChannel (b ω) geometry measured source (K ω) hbar q
    let ν := 2 * Real.pi * (n : ℝ) / β
    LinearMap.finiteWeightedSum weight (fun ω =>
      peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar hβ n (g ω) lam) =
      LinearMap.finiteWeightedSum weight (fun ω =>
        (channel ω).finiteComplexEnergyResponse (system ω) (data ω) (Complex.I * (ν : ℂ)) +
          (if n = 0 then (β : ℂ) else 0) *
            (finiteLehmannTableOfEigenbasis (system ω) (data ω)
              (channel ω).measured (channel ω).source).zeroModeCovariance) := by
  dsimp only
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext ω
  simpa only [hhbar ω] using
    (peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode (b ω) geometry measured source
      (K ω) (ε ω) β μ q hβ n (g ω) lam (system ω) (hK ω) (hH ω) (data ω) (hp ω))

/-- The finite weighted average of the normalized thermal responses equals
the average of their physical positive-Matsubara response channels.
The compatible Gibbs data and grand-canonical Hamiltonian are supplied
for every configuration; a common physical Planck constant is required. -/
theorem finiteWeightedSum_peierlsThermalResponse_eq_channelResponse
    {Ω ι : Type*} [Fintype Ω] [Finite ι] [Nonempty ι] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hhbar : ∀ ω, (system ω).hbar = hbar)
    (hK : ∀ ω i, K ω (b ω i) = (ε ω i : ℂ) • b ω i)
    (hH : ∀ ω, (system ω).hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (b ω)
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K ω - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg (g ω)))
    (data : ∀ ω, EnergyEigenbasisLehmannData (system ω) ι)
    (hp : ∀ ω m, (data ω).probability m = eigenbasisGibbsProbability (data ω).energy β m) :
    let channel := fun ω => peierlsResponseChannel (b ω) geometry measured source (K ω) hbar q
    let ν := 2 * Real.pi * (n : ℝ) / β
    LinearMap.finiteWeightedSum weight (fun ω =>
      peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar hβ.ne' n (g ω) lam) =
      LinearMap.finiteWeightedSum weight (fun ω =>
        (channel ω).infiniteTimeAdiabaticResponse (freePropagatorGroup (system ω)) (system ω).hbar
          ((eigenbasisDensityOperator (system ω) (data ω)).expectation) 0 (ν / (system ω).hbar)
          (adiabaticIntegrable_of_bounded_pos (system ω) _ _ _ 0 _
            (div_pos (show 0 < ν by dsimp only [ν]; positivity) (system ω).hbar_pos)).lag) := by
  dsimp only
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext ω
  simpa only [← hhbar ω] using
    (integral_peierlsThermalTrace_eq_channelResponse (b ω) geometry measured source
      (K ω) (ε ω) β μ q hβ n hn (g ω) lam (system ω) (hK ω) (hH ω) (data ω) (hp ω))

end

end SecondQuantization.Fermionic.Transport
