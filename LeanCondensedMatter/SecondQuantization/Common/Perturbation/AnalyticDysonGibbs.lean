import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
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

private def hilbertTransport : FiniteContinuousOperator Config ≃ₐ[ℂ]
    (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
  (finiteContinuousOperatorAlgEquiv (Config := Config)).symm.trans finiteHilbertOperatorAlgEquiv

private theorem hilbertTransport_apply (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    hilbertTransport (finiteContinuousOperatorAlgEquiv A) = finiteHilbertOperatorAlgEquiv A := by
  simp [hilbertTransport]

private theorem trace_eq_trace_hilbertTransport (X : FiniteContinuousOperator Config) :
    finiteDimensionalOperatorTrace X = finiteDimensionalOperatorTrace (hilbertTransport X) := by
  obtain ⟨Y, rfl⟩ := finiteContinuousOperatorAlgEquiv.surjective X
  rw [hilbertTransport_apply, finiteDimensionalOperatorTrace_finiteContinuousOperator,
    finiteDimensionalOperatorTrace_apply]
  exact (LinearMap.trace_map ((finiteHilbertFockEquiv (Config := Config)).conjAlgEquiv ℂ) Y).symm

private theorem hilbertTransport_exp
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (lam : ℂ) (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) (t : ℝ) :
    hilbertTransport (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) =
      gibbsOp H t := by
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have he : Continuous (hilbertTransport (Config := Config)) :=
    (hilbertTransport (Config := Config)).toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp _ he, gibbsOp_eq_exp, hH]
  simp only [continuousInteractingHamiltonian, continuousDiagonalHamiltonian,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add, hilbertTransport_apply]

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
  simp only [analyticNormalizedOneInsertionTrace, analyticDysonPartitionFunction,
    gibbsState_expectation_eq_trace_mul_inv, trace_eq_trace_hilbertTransport, map_mul,
    hilbertTransport_exp energy V lam H hH, hilbertTransport_apply]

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
  have hcompose : gibbsOp H β * gibbsOp H (-τ) = gibbsOp H (β - τ) := by
    rw [gibbsOp_mul, sub_eq_add_neg]
  simp only [analyticConnectedTwoInsertionTrace, analyticDysonPartitionFunction,
    sub_zero, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one, trace_eq_trace_hilbertTransport,
    map_mul, hilbertTransport_exp energy V lam H hH, hilbertTransport_apply,
    connectedCorrelation, imaginaryTimeEvolution, gibbsState_expectation_eq_trace_mul_inv,
    ← mul_assoc, hcompose]

/-- On the entire integer Matsubara grid, the integrated connected trace
plus the normalized contact is the channel's complex-energy response
plus the static covariance at zero index. The covariance includes every
equal-energy pair, rather than only diagonal matrix elements. -/
theorem integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_complexEnergyResponse_add_zeroMode
    [Nonempty Config] {ι : Type*} [Fintype ι] [Nonempty ι]
    (energy : Config → ℝ) (V A B C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (hβ : β ≠ 0) (n : ℤ) (lam : ℂ)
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
      channel.finiteComplexEnergyResponse system data (Complex.I * (ν : ℂ)) +
        (if n = 0 then (β : ℂ) else 0) *
          (finiteLehmannTableOfEigenbasis system data channel.measured channel.source).zeroModeCovariance := by
  have hc : analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv C) β lam =
      eigenbasisNormalizedFunctional system data channel.observableVariation := by
    rw [analyticNormalizedOneInsertionTrace_eq_gibbs_expectation energy V C β lam
      system.hamiltonian hH, ← hC, gibbsState_eq_eigenbasisGibbsDensityOperator
      system.hamiltonian β data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
      data.hamiltonian_apply_basis, eigenbasisNormalizedFunctional_apply]
    apply DensityOperator.expectation_eq_tsum_diagonal
    intro i
    rw [eigenbasisGibbsDensityOperator_apply_basis, hp]
  dsimp only
  simp_rw [analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation
    energy V A B β _ lam system.hamiltonian hH]
  rw [gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β
    data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
    data.hamiltonian_apply_basis, ← hA, ← hB,
    integral_gibbs_connectedCorrelation_imaginaryTime_eq_response_add_zeroMode
      system data channel.measured channel.source β hβ n hp,
    hc, ResponseChannel.finiteComplexEnergyResponse]
  abel

end

end SecondQuantization.Common
