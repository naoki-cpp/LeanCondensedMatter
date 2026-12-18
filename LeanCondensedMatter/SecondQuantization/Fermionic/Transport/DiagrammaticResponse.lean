import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservableThermal
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonGibbs
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.GeometricCurrent
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ParticleHoleBubble
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.OneBodyExpectation
import LeanCondensedMatter.Transport.FiniteConductivityTable

set_option linter.style.header false

/-!
# Peierls response in fermionic diagram coordinates

The measured and source currents and mixed contact are the one-body
Peierls operators (Nourafkan–Tremblay, PRB 98, 165130 (2018),
Eqs. (11), (12), (14)), transported through the same chosen one-particle
basis. The interaction is source-independent here: this theorem does not
supply interaction-induced source vertices for a general quartic coupling.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse
open scoped BigOperators

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]

/-- The configuration-wise normalized Peierls thermal response at fixed
one-body current and contact vertices. The quartic coupling varies while
the one-body vertices remain fixed. -/
def peierlsThermalResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (m : ℤ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (z : ℂ) : ℂ :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let C := J (-(J K source)) measured
  let energy := fermionEnergy (fun k => ε k - μ)
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
  let A := Common.finiteContinuousOperatorAlgEquiv
    (bilinearObservableInsertion ε 0 (fun i j => b.repr (J K measured (b j)) i))
  let B := Common.finiteContinuousOperatorAlgEquiv
    (bilinearObservableInsertion ε 0 (fun i j => b.repr (J K source (b j)) i))
  let D := Common.finiteContinuousOperatorAlgEquiv
    (bilinearObservableInsertion ε 0 (fun i j => b.repr (C (b j)) i))
  let ν := 2 * Real.pi * (m : ℝ) / β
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
    (g : Common.QuarticVertexLabel Mode → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (system.hbar : ℂ) (q : ℂ)
    let C := J (-(J K source)) measured
    let channel : ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)) :=
      ⟨AlgebraicFock.finiteHilbertDgamma b (J K measured),
        AlgebraicFock.finiteHilbertDgamma b (J K source), AlgebraicFock.finiteHilbertDgamma b C⟩
    let ν := 2 * Real.pi * (n : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q system.hbar n g lam =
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
  dsimp only [peierlsThermalResponse]
  apply Common.integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_complexEnergyResponse_add_zeroMode
    _ _ _ _ _ β hβ n lam system hH data hp
  all_goals exact finiteHilbertDgamma_eq_bilinearObservableInsertion_zero b _ ε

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
    (g : Common.QuarticVertexLabel Mode → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (system.hbar : ℂ) (q : ℂ)
    let C := J (-(J K source)) measured
    let channel : ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)) :=
      ⟨AlgebraicFock.finiteHilbertDgamma b (J K measured),
        AlgebraicFock.finiteHilbertDgamma b (J K source), AlgebraicFock.finiteHilbertDgamma b C⟩
    let ν := 2 * Real.pi * (n : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q system.hbar n g lam =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) 0 (ν / system.hbar) := by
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

/-- Every coupling Taylor coefficient of the Peierls thermal response is
the integrated connected diagram coefficient plus the normalized contact
coefficient. The current and contact vertices are fixed as coupling varies;
the identity with the channel response holds at compatible Gibbs systems
by `integral_peierlsThermalTrace_eq_channelResponse`. -/
theorem analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (m : ℤ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (n : ℕ) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let C := J (-(J K source)) measured
    let a := fun i j => b.repr (J K measured (b j)) i
    let c := fun i j => b.repr (J K source (b j)) i
    let d := fun i j => b.repr (C (b j)) i
    let w := fun t : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
    AnalyticAt ℂ (peierlsThermalResponse b geometry measured source K ε β μ q hbar m g) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar m g)) =
      (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
        (connectedBilinearObservableDysonSeries ε β μ t 0 g a c)) +
      PowerSeries.coeff n (normalizedSingleObservableDysonSeries ε β μ 0 g d) := by
  dsimp only [peierlsThermalResponse]
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let a := fun i j => b.repr (J K measured (b j)) i
  let c := fun i j => b.repr (J K source (b j)) i
  let d := fun i j => b.repr (J (-(J K source)) measured (b j)) i
  let energy := fermionEnergy (fun k => ε k - μ)
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
  let A := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 a)
  let B := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 c)
  let D := Common.finiteContinuousOperatorAlgEquiv (bilinearObservableInsertion ε 0 d)
  let w := fun t : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  let f := fun z : ℂ => ∫ t in (0 : ℝ)..β, w t *
    Common.analyticConnectedTwoInsertionTrace energy V A B β t 0 z
  let h := Common.analyticNormalizedOneInsertionTrace energy V D β
  change AnalyticAt ℂ (f + h) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries (f + h)) =
    (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
      (connectedBilinearObservableDysonSeries ε β μ t 0 g a c)) +
    PowerSeries.coeff n (normalizedSingleObservableDysonSeries ε β μ 0 g d)
  have hf : AnalyticAt ℂ f 0 :=
    (Common.analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace
      energy V A B hβ.le w hw n).1
  have hh := hasFPowerSeriesAt_normalizedSingleObservableDysonSeries ε β μ hβ.le g d
  refine ⟨hf.add hh.analyticAt, ?_⟩
  rw [PowerSeries.taylorSeries_add hf hh.analyticAt, map_add]
  exact congrArg₂ (· + ·)
    (coeff_taylorSeries_integral_eq_connectedBilinearObservableDysonSeries
      ε β μ hβ.le g a c w hw n)
    (congrArg (fun S : PowerSeries ℂ => PowerSeries.coeff n S)
      (PowerSeries.hasFPowerSeriesAt_coeff_iff.mp hh).2)

/-- The zero-coupling one-particle evaluation table for the same Peierls
vertices, including the Fermi-occupation contact expectation. -/
def freePeierlsConductivityTable
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) : QuantumTheory.Transport.FiniteConductivityTable Mode :=
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let C := J (-(J K source)) measured
  ⟨{ energy := ε
     probability := Common.thermalOccupation .fermion (fun i => ε i - μ) β
     matrixA := fun i j => b.repr (J K measured (b j)) i
     matrixB := fun i j => b.repr (J K source (b j)) i },
    ∑ i, b.repr (C (b i)) i * (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)⟩

omit [LinearOrder Mode] in
/-- Fermi occupations agree throughout an equal-energy block, so the
regular one-particle Peierls response has no zero-energy pole. This does
not remove the zero Matsubara covariance or the conductivity's independent
static contact residual. -/
theorem freePeierlsConductivityTable_residueAt_zero
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) :
    (freePeierlsConductivityTable b geometry measured source K ε β μ q hbar).lehmann.residueAt 0 = 0 := by
  unfold FiniteLehmannTable.residueAt
  apply Finset.sum_eq_zero
  intro mn hm
  have he : ε mn.1 = ε mn.2 := by
    simpa [freePeierlsConductivityTable, sub_eq_zero] using (Finset.mem_filter.mp hm).2
  simp [FiniteLehmannTable.transitionNumerator, freePeierlsConductivityTable, Common.thermalOccupation, he]

/-- The zeroth coupling response, on the entire Matsubara grid, is the
one-particle Lehmann function plus the occupation-weighted contact and the
free equal-energy covariance at zero index. The latter is a particle-hole
covariance, not the covariance of a normalized one-particle state. -/
theorem peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (m : ℤ)
    (g : Common.QuarticVertexLabel Mode → ℂ) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    let ν := 2 * Real.pi * (m : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q hbar m g 0 =
      finiteLehmannTableComplexEnergyResponse T.lehmann (Complex.I * (ν : ℂ)) +
        T.contact + (if m = 0 then (β : ℂ) else 0) *
          freeBilinearZeroModeCovariance ε β μ T.lehmann.matrixA T.lehmann.matrixB := by
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
  let a := fun i j => b.repr (J K measured (b j)) i
  let c := fun i j => b.repr (J K source (b j)) i
  let d := fun i j => b.repr (J (-(J K source)) measured (b j)) i
  let ν := 2 * Real.pi * (m : ℝ) / β
  have h := (analyticAt_and_coeff_taylorSeries_peierlsThermalResponse
    b geometry measured source K ε β μ q hbar hβ m g 0).2
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_taylorSeries] at h
  dsimp only at h ⊢
  rw [h]
  rw [constantCoeff_normalizedSingleObservableDysonSeries_eq_gibbs ε β μ 0 hβ.le g,
    finiteGibbsExpectation_bilinearObservableInsertion_zero]
  have hb : (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      PowerSeries.constantCoeff (connectedBilinearObservableDysonSeries ε β μ t 0 g a c)) =
      (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
        connectedCorrelation
          (Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β)
          (bilinearObservableInsertion ε t a) (bilinearObservableInsertion ε 0 c)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hβ.le] at ht
    dsimp only
    rw [constantCoeff_connectedBilinearObservableDysonSeries_eq_gibbs ε β μ t 0 hβ.le g,
      ite_eq_right (not_lt_of_ge ht.1)]
    rfl
  change (∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      PowerSeries.constantCoeff (connectedBilinearObservableDysonSeries ε β μ t 0 g a c)) +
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
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (hhbar : 0 < hbar)
    (m : ℤ) (hm : 0 < m) (g : Common.QuarticVertexLabel Mode → ℂ) :
    let ν := 2 * Real.pi * (m : ℝ) / β
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume 0 (ν / hbar)
      (peierlsThermalResponse b geometry measured source K ε β μ q hbar m g 0) =
      QuantumTheory.Transport.finiteConductivityTableValue volume hbar 0 (ν / hbar)
        (freePeierlsConductivityTable b geometry measured source K ε β μ q hbar) := by
  dsimp only
  rw [peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode
    b geometry measured source K ε β μ q hbar hβ m g,
    ite_eq_right hm.ne', zero_mul, add_zero,
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential,
    QuantumTheory.Transport.finiteConductivityTableValue,
    finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hhbar.ne',
    Complex.ofReal_zero, mul_zero, zero_add, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ hhbar.ne']

/-- At every coupling order, the Taylor coefficient of the finite quenched
Peierls response is the weighted sum of the integrated connected diagram
coefficient and the normalized contact coefficient at each configuration.
No ensemble-averaged partition denominator is introduced. -/
theorem coeff_taylorSeries_finiteWeightedSum_peierlsThermalResponse
    {Ω : Type*} [Fintype Ω] (weight : Ω → ℂ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (m : ℤ)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ) (n : ℕ) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let a := fun ω i j => (b ω).repr (J (K ω) measured (b ω j)) i
    let c := fun ω i j => (b ω).repr (J (K ω) source (b ω j)) i
    let d := fun ω i j => (b ω).repr (J (-(J (K ω) source)) measured (b ω j)) i
    let w := fun t : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / β : ℝ) : ℂ) * (t : ℂ))
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
      LinearMap.finiteWeightedSum weight (fun ω =>
        peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar m (g ω) z))) =
      LinearMap.finiteWeightedSum weight (fun ω =>
        (∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
          (connectedBilinearObservableDysonSeries (ε ω) β μ t 0 (g ω) (a ω) (c ω))) +
        PowerSeries.coeff n (normalizedSingleObservableDysonSeries (ε ω) β μ 0 (g ω) (d ω))) := by
  dsimp only
  let F (ω : Ω) := peierlsThermalResponse (b ω) geometry measured source
    (K ω) (ε ω) β μ q hbar m (g ω)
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
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) (hβ : β ≠ 0) (n : ℤ)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ) (lam : ℂ)
    (system : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hhbar : ∀ ω, (system ω).hbar = hbar)
    (hK : ∀ ω i, K ω (b ω i) = (ε ω i : ℂ) • b ω i)
    (hH : ∀ ω, (system ω).hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (b ω)
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K ω - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg (g ω)))
    (data : ∀ ω, EnergyEigenbasisLehmannData (system ω) ι)
    (hp : ∀ ω m, (data ω).probability m = eigenbasisGibbsProbability (data ω).energy β m) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let channel := fun ω : Ω =>
      (⟨AlgebraicFock.finiteHilbertDgamma (b ω) (J (K ω) measured),
        AlgebraicFock.finiteHilbertDgamma (b ω) (J (K ω) source),
        AlgebraicFock.finiteHilbertDgamma (b ω) (J (-(J (K ω) source)) measured)⟩ :
          ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)))
    let ν := 2 * Real.pi * (n : ℝ) / β
    LinearMap.finiteWeightedSum weight (fun ω =>
      peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar n (g ω) lam) =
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
    (ε : Ω → Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ) (lam : ℂ)
    (system : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hhbar : ∀ ω, (system ω).hbar = hbar)
    (hK : ∀ ω i, K ω (b ω i) = (ε ω i : ℂ) • b ω i)
    (hH : ∀ ω, (system ω).hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (b ω)
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K ω - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg (g ω)))
    (data : ∀ ω, EnergyEigenbasisLehmannData (system ω) ι)
    (hp : ∀ ω m, (data ω).probability m = eigenbasisGibbsProbability (data ω).energy β m) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
    let channel := fun ω : Ω =>
      (⟨AlgebraicFock.finiteHilbertDgamma (b ω) (J (K ω) measured),
        AlgebraicFock.finiteHilbertDgamma (b ω) (J (K ω) source),
        AlgebraicFock.finiteHilbertDgamma (b ω) (J (-(J (K ω) source)) measured)⟩ :
          ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)))
    let ν := 2 * Real.pi * (n : ℝ) / β
    LinearMap.finiteWeightedSum weight (fun ω =>
      peierlsThermalResponse (b ω) geometry measured source (K ω) (ε ω) β μ q hbar n (g ω) lam) =
      LinearMap.finiteWeightedSum weight (fun ω =>
        (channel ω).infiniteTimeAdiabaticResponse (freePropagatorGroup (system ω)) hbar
          (eigenbasisNormalizedFunctional (system ω) (data ω)) 0 (ν / hbar)) := by
  dsimp only
  apply congrArg (LinearMap.finiteWeightedSum weight (E := ℂ))
  funext ω
  simpa only [hhbar ω] using
    (integral_peierlsThermalTrace_eq_channelResponse (b ω) geometry measured source
      (K ω) (ε ω) β μ q hβ n hn (g ω) lam (system ω) (hK ω) (hH ω) (data ω) (hp ω))

end

end SecondQuantization.Fermionic.Transport
