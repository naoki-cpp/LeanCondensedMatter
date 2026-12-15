import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara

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
    rw [hH, continuousInteractingHamiltonian, continuousDiagonalHamiltonian]
    simp [e]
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
  simp only [← mul_assoc, hcompose]

end

end SecondQuantization.Common
