import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Analysis.Dyson.Volterra
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import LeanCondensedMatter.Math.OperatorTheory.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Ring

set_option linter.style.header false

/-!
# Exponential realization of the interaction-picture Dyson evolution

For finite configuration spaces, the generic Dyson evolution driven by the transported
interaction-picture family is identified with the ordered product of the free and interacting
operator exponentials. Undoing the free evolution gives the Gibbs propagator series
shared by the partition function and thermal insertion traces.
-/

namespace SecondQuantization
namespace Common

open Set

noncomputable section

variable {Config : Type*} [Fintype Config]

/-- The continuous free evolution is the Banach-algebra exponential of the diagonal
Hamiltonian. -/
theorem continuousDiagonalEvolution_eq_exp (energy : Config → ℝ) (τ : ℝ) :
    continuousDiagonalEvolution energy τ =
      NormedSpace.exp (τ • continuousDiagonalHamiltonian energy) := by
  apply finiteContinuousOperator_ext_basis
  intro c
  rw [continuousDiagonalEvolution_basis_apply, Complex.exp_eq_exp_ℂ]
  symm
  apply NormedSpace.exp_apply_of_eigenvector
  change (τ : ℂ) • continuousDiagonalHamiltonian energy (finiteAnalyticBasis c) = _
  rw [continuousDiagonalHamiltonian, ← finiteAnalyticFockEquiv_basisState,
    finiteContinuousOperator_equiv_apply, Finsupp.diagonalOperator_single, map_smul,
    smul_smul, Complex.ofReal_mul]

/-- The finite Fock realization agrees with basis-independent exponential conjugation. -/
theorem continuousInteractionPicture_eq_expConj (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    continuousInteractionPicture energy V τ =
      NormedSpace.expConj (continuousDiagonalHamiltonian energy)
        (finiteContinuousOperatorAlgEquiv V) τ := by
  rw [continuousInteractionPicture_eq_conj, continuousDiagonalEvolution_eq_exp,
    continuousDiagonalEvolution_eq_exp, NormedSpace.expConj, neg_smul, smul_neg, mul_assoc]

/-- The exact operator-exponential candidate for the interaction-picture Dyson evolution. -/
private noncomputable def dysonExponentialCandidate (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (lam : ℂ) : FiniteContinuousOperator Config :=
  NormedSpace.exp (τ • continuousDiagonalHamiltonian energy) *
    NormedSpace.exp (τ • (- continuousInteractingHamiltonian energy V lam))

/-- Multiplying the exact candidate by the interaction-picture operator cancels the two free
propagators in the middle. -/
private theorem continuousInteractionPicture_mul_dysonExponentialCandidate
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (lam : ℂ) :
    continuousInteractionPicture energy V τ *
        dysonExponentialCandidate energy V τ lam =
      continuousDiagonalEvolution energy τ *
        (finiteContinuousOperatorAlgEquiv V *
          NormedSpace.exp (τ • (- continuousInteractingHamiltonian energy V lam))) := by
  rw [continuousInteractionPicture_eq_expConj, NormedSpace.expConj, dysonExponentialCandidate,
    smul_neg, ← neg_smul, ← continuousDiagonalEvolution_eq_exp energy τ,
    ← continuousDiagonalEvolution_eq_exp energy (-τ)]
  simp only [mul_assoc]
  rw [← mul_assoc (continuousDiagonalEvolution energy (-τ)),
    continuousDiagonalEvolution_neg_comp, one_mul]

/-- The exact candidate solves the same interaction-picture differential equation as the Dyson
series. -/
private theorem hasDerivAt_dysonExponentialCandidate_interactionPicture
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (lam : ℂ) :
    HasDerivAt (fun σ : ℝ => dysonExponentialCandidate energy V σ lam)
      (-(lam • (continuousInteractionPicture energy V τ *
        dysonExponentialCandidate energy V τ lam))) τ := by
  have hderiv :
      NormedSpace.exp (τ • continuousDiagonalHamiltonian energy) *
          (-(lam • finiteContinuousOperatorAlgEquiv V)) *
          NormedSpace.exp (τ • (- continuousInteractingHamiltonian energy V lam)) =
        -(lam • (continuousInteractionPicture energy V τ *
          dysonExponentialCandidate energy V τ lam)) := by
    rw [continuousInteractionPicture_mul_dysonExponentialCandidate,
      continuousDiagonalEvolution_eq_exp, mul_neg, mul_smul_comm, neg_mul, smul_mul_assoc,
      mul_assoc]
  rw [← hderiv]
  unfold dysonExponentialCandidate
  convert (hasDerivAt_exp_smul_const (continuousDiagonalHamiltonian energy) τ).mul
      (hasDerivAt_exp_smul_const' (- continuousInteractingHamiltonian energy V lam) τ)
      using 1
  rw [continuousInteractingHamiltonian]
  noncomm_ring


/-- For nonnegative imaginary time, the interaction-picture Dyson evolution is the ordered product
of the free and interacting operator exponentials. -/
theorem dysonEvolution_eq_ordered_exp (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {τ : ℝ} (hτ : 0 ≤ τ) (lam : ℂ) :
    Dyson.evolution (continuousInteractionPicture energy V) lam τ =
      NormedSpace.exp (τ • continuousDiagonalHamiltonian energy) *
        NormedSpace.exp (τ • (- continuousInteractingHamiltonian energy V lam)) := by
  have hderiv := fun t => hasDerivAt_dysonExponentialCandidate_interactionPicture energy V t lam
  have hcont := continuous_continuousInteractionPicture energy V
  have hEq := Dyson.eqOn_evolution_of_volterra_of_continuousOn (β := τ)
    (V := continuousInteractionPicture energy V)
    (U := fun t : ℝ => dysonExponentialCandidate energy V t lam)
    ContinuousLinearMap.norm_id_le hcont.continuousOn lam
    (continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt).continuousOn
    (fun t _ => Dyson.eq_one_sub_integral_of_hasDerivAt hcont lam
      (by simp [dysonExponentialCandidate]) hderiv t)
  simpa [dysonExponentialCandidate] using (hEq ⟨hτ, le_rfl⟩).symm

/-- At the thermal endpoint, left multiplication by the inverse free evolution leaves the
interacting Gibbs exponential. -/
theorem continuousDiagonalEvolution_neg_mul_dysonEvolution_eq_exp
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {β : ℝ} (hβ : 0 ≤ β) (lam : ℂ) :
    continuousDiagonalEvolution energy (-β) *
        Dyson.evolution (continuousInteractionPicture energy V) lam β =
      NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) := by
  rw [dysonEvolution_eq_ordered_exp energy V hβ lam]
  rw [← continuousDiagonalEvolution_eq_exp energy β]
  rw [← mul_assoc, continuousDiagonalEvolution_neg_comp, one_mul]
  congr 1
  simp [smul_neg, neg_smul]

/-- Coefficient of the interacting imaginary-time propagator, obtained by
undoing the free evolution of the canonical Dyson coefficient. -/
def dysonPropagatorCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (t : ℝ) (n : ℕ) :
    FiniteContinuousOperator Config :=
  continuousDiagonalEvolution energy (-t) *
    finiteContinuousOperatorAlgEquiv (dysonCoeff energy V n t)

/-- The interacting imaginary-time propagator is the sum of its Dyson
coefficients, absolutely convergent at every complex coupling. -/
theorem hasSum_dysonPropagatorCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {t : ℝ} (ht : 0 ≤ t) (lam : ℂ) :
    HasSum (fun n => lam ^ n • dysonPropagatorCoeff energy V t n)
      (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) := by
  have hs := (Dyson.hasSum_evolution_of_continuousOn (β := t)
    (V := continuousInteractionPicture energy V) ContinuousLinearMap.norm_id_le
    (continuous_continuousInteractionPicture energy V).continuousOn lam
    ⟨ht, le_rfl⟩).mul_left (continuousDiagonalEvolution energy (-t))
  rw [continuousDiagonalEvolution_neg_mul_dysonEvolution_eq_exp energy V ht lam] at hs
  simpa only [dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff,
    mul_smul_comm] using hs

end
end Common
end SecondQuantization
