import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime

set_option linter.style.header false

/-!
# Hilbert-space Gibbs interpretation of finite Dyson traces

The normed coordinate and Euclidean Hilbert realizations transport the
same algebraic endomorphisms. For a self-adjoint interacting Hamiltonian,
the connected trace with its second insertion at zero is the canonical
Gibbs connected correlation used by the finite Lehmann response.
-/

namespace SecondQuantization.Common

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap

noncomputable section

variable {Config : Type*} [Fintype Config]

private theorem trace_hilbert_transport (X : FiniteContinuousOperator Config) :
    finiteDimensionalOperatorTrace
      (finiteHilbertOperatorAlgEquiv (finiteContinuousOperatorAlgEquiv.symm X)) =
      finiteDimensionalOperatorTrace X := by
  obtain ⟨Y, rfl⟩ := finiteContinuousOperatorAlgEquiv.surjective X
  rw [AlgEquiv.symm_apply_apply, finiteDimensionalOperatorTrace_finiteContinuousOperator,
    finiteDimensionalOperatorTrace_apply]
  change LinearMap.trace ℂ (FiniteHilbertFock Config)
      ((finiteHilbertFockEquiv (Config := Config)).conjAlgEquiv ℂ Y) = _
  exact LinearMap.trace_map ((finiteHilbertFockEquiv (Config := Config)).conjAlgEquiv ℂ) Y

/-- At a self-adjoint interacting Hamiltonian, the normalized one-insertion
trace is the canonical Gibbs expectation of the same Hilbert operator. -/
theorem analyticNormalizedOneInsertionTrace_eq_gibbs_expectation
    [Nonempty Config] (energy : Config → ℝ)
    (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (lam : ℂ)
    (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) :
    analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A) β lam =
      (gibbsState H β).expectation (finiteHilbertOperatorAlgEquiv A) := by
  let e := (finiteContinuousOperatorAlgEquiv (Config := Config)).symm.trans
    (finiteHilbertOperatorAlgEquiv (Config := Config))
  let K := continuousInteractingHamiltonian energy V lam
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hK : e K = H.1 := by
    dsimp only [K, continuousInteractingHamiltonian, continuousDiagonalHamiltonian]
    rw [hH]
    simp [e]
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hheat : e (NormedSpace.exp ((-β) • K)) = gibbsOp H β := by
    rw [NormedSpace.map_exp e he, gibbsOp_eq_exp]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hK]
  have hA : e (finiteContinuousOperatorAlgEquiv A) = finiteHilbertOperatorAlgEquiv A := by simp [e]
  have htrace (T : FiniteContinuousOperator Config) :
      finiteDimensionalOperatorTrace T = finiteDimensionalOperatorTrace (e T) :=
    (trace_hilbert_transport T).symm
  rw [analyticNormalizedOneInsertionTrace, analyticDysonPartitionFunction,
    gibbsState_expectation_eq_trace_mul_inv]
  change finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K) *
      finiteContinuousOperatorAlgEquiv A) *
      (finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K)))⁻¹ = _
  rw [htrace (_ * _), htrace (NormedSpace.exp ((-β) • K)), map_mul, hheat, hA]

/-- The connected thermal trace with the source at zero time is the
canonical Gibbs connected correlation of the corresponding Hilbert operators.
Self-adjointness is required of the supplied interacting Hamiltonian;
no spectral basis, contact convention or frequency limit is assumed. -/
theorem analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation
    [Nonempty Config] (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β τ : ℝ) (lam : ℂ)
    (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) :
    analyticConnectedTwoInsertionTrace energy V
      (finiteContinuousOperatorAlgEquiv A) (finiteContinuousOperatorAlgEquiv B)
      β τ 0 lam =
      connectedCorrelation (fun X => (gibbsState H β).expectation X)
        (imaginaryTimeEvolution H τ (finiteHilbertOperatorAlgEquiv A))
        (finiteHilbertOperatorAlgEquiv B) := by
  let e := (finiteContinuousOperatorAlgEquiv (Config := Config)).symm.trans
    (finiteHilbertOperatorAlgEquiv (Config := Config))
  let K := continuousInteractingHamiltonian energy V lam
  let X := finiteHilbertOperatorAlgEquiv A
  let Y := finiteHilbertOperatorAlgEquiv B
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hK : e K = H.1 := by
    dsimp only [K, continuousInteractingHamiltonian, continuousDiagonalHamiltonian]
    rw [hH]
    simp [e]
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hheat (t : ℝ) : e (NormedSpace.exp ((-t) • K)) = gibbsOp H t := by
    rw [NormedSpace.map_exp e he, gibbsOp_eq_exp]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hK]
  have hX : e (finiteContinuousOperatorAlgEquiv A) = X := by simp [e, X]
  have hY : e (finiteContinuousOperatorAlgEquiv B) = Y := by simp [e, Y]
  have htrace (T : FiniteContinuousOperator Config) :
      finiteDimensionalOperatorTrace T = finiteDimensionalOperatorTrace (e T) :=
    (trace_hilbert_transport T).symm
  have hZ : analyticDysonPartitionFunction energy β V lam =
      finiteDimensionalOperatorTrace (gibbsOp H β) := by
    unfold analyticDysonPartitionFunction
    change finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K)) = _
    rw [htrace (NormedSpace.exp ((-β) • K)), hheat]
  unfold analyticConnectedTwoInsertionTrace
  simp only [sub_zero, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one, hZ]
  change finiteDimensionalOperatorTrace
      (NormedSpace.exp ((-(β - τ)) • K) * finiteContinuousOperatorAlgEquiv A *
        (NormedSpace.exp ((-τ) • K) * finiteContinuousOperatorAlgEquiv B)) *
      (finiteDimensionalOperatorTrace (gibbsOp H β))⁻¹ -
      (finiteDimensionalOperatorTrace (NormedSpace.exp ((-(β - τ)) • K) *
        finiteContinuousOperatorAlgEquiv A * NormedSpace.exp ((-τ) • K)) *
        (finiteDimensionalOperatorTrace (gibbsOp H β))⁻¹) *
      (finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K) *
        finiteContinuousOperatorAlgEquiv B) * (finiteDimensionalOperatorTrace (gibbsOp H β))⁻¹) = _
  rw [htrace (_ * _ * (_ * _)), htrace (_ * _ * _), htrace (_ * finiteContinuousOperatorAlgEquiv B)]
  simp only [map_mul, hheat, hX, hY]
  unfold connectedCorrelation imaginaryTimeEvolution
  simp only [gibbsState_expectation_eq_trace_mul_inv]
  have hcompose : gibbsOp H β * gibbsOp H (-τ) = gibbsOp H (β - τ) := by
    rw [gibbsOp_mul, sub_eq_add_neg]
  simp only [← mul_assoc, hcompose, X, Y]

/-- At positive bosonic Matsubara index the Fourier transform of the
interacting connected trace plus the explicit channel contact is the
fixed-rate channel response. The supplied eigenbasis and Gibbs weights
must describe the same interacting Hamiltonian. No zero-mode or
real-frequency boundary limit is inferred. -/
theorem integral_analyticConnectedTwoInsertionTrace_eq_channelResponse
    [Nonempty Config] {ι : Type*} [Finite ι] [Nonempty ι]
    (energy : Config → ℝ) (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n) (lam : ℂ)
    (system : BoundedFreeSystem (FiniteHilbertFock Config))
    (hH : system.hamiltonian.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m)
    (channel : ResponseChannel (FiniteHilbertFock Config))
    (hA : channel.measured = finiteHilbertOperatorAlgEquiv A)
    (hB : channel.source = finiteHilbertOperatorAlgEquiv B) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      analyticConnectedTwoInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A)
        (finiteContinuousOperatorAlgEquiv B) β τ 0 lam) +
      eigenbasisNormalizedFunctional system data channel.observableVariation =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) 0 (ν / system.hbar) := by
  dsimp only
  simp_rw [analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation
    energy V A B β _ lam system.hamiltonian hH]
  rw [gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β
    data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
    data.hamiltonian_apply_basis]
  rw [← hA, ← hB,
    integral_gibbs_connectedCorrelation_imaginaryTime_eq_susceptibility
      system data channel.measured channel.source β hβ n hn hp,
    ResponseChannel.infiniteTimeAdiabaticResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility]

/-- The same positive Matsubara channel identity with the contact expressed
as its normalized one-insertion thermal trace. Both traces use the same
interacting Hamiltonian and partition function. -/
theorem integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_channelResponse
    [Nonempty Config] {ι : Type*} [Finite ι] [Nonempty ι]
    (energy : Config → ℝ) (V A B C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n) (lam : ℂ)
    (system : BoundedFreeSystem (FiniteHilbertFock Config))
    (hH : system.hamiltonian.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m)
    (channel : ResponseChannel (FiniteHilbertFock Config))
    (hA : channel.measured = finiteHilbertOperatorAlgEquiv A)
    (hB : channel.source = finiteHilbertOperatorAlgEquiv B)
    (hC : channel.observableVariation = finiteHilbertOperatorAlgEquiv C) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      analyticConnectedTwoInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A)
        (finiteContinuousOperatorAlgEquiv B) β τ 0 lam) +
      analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv C) β lam =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) 0 (ν / system.hbar) := by
  dsimp only
  have hρ : eigenbasisDensityOperator system data =
      eigenbasisGibbsDensityOperator data.basis data.energy β
        (eigenbasisGibbsSummable_of_finite data.energy β) := by
    apply DensityOperator.ext
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr data.basis.dense_span)
    rintro _ ⟨i, rfl⟩
    rw [eigenbasisDensityOperator_apply_basis, eigenbasisGibbsDensityOperator_apply_basis, hp]
  have hcontact : analyticNormalizedOneInsertionTrace energy V
      (finiteContinuousOperatorAlgEquiv C) β lam =
      eigenbasisNormalizedFunctional system data channel.observableVariation := by
    rw [analyticNormalizedOneInsertionTrace_eq_gibbs_expectation energy V C β lam
      system.hamiltonian hH, ← hC, gibbsState_eq_eigenbasisGibbsDensityOperator
      system.hamiltonian β data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
      data.hamiltonian_apply_basis, ← hρ]
    rfl
  rw [hcontact]
  exact integral_analyticConnectedTwoInsertionTrace_eq_channelResponse
    energy V A B β hβ n hn lam system hH data hp channel hA hB

end

end SecondQuantization.Common
