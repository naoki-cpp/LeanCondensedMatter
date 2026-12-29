import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Analysis.Dyson.EvolutionProperties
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

/-- For either sign of imaginary time, the interaction-picture Dyson evolution is the ordered product
of the free and interacting operator exponentials. -/
theorem dysonEvolution_eq_ordered_exp (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (lam : ℂ) :
    Dyson.evolution (continuousInteractionPicture energy V) lam τ =
      NormedSpace.exp (τ • continuousDiagonalHamiltonian energy) *
        NormedSpace.exp (τ • (- continuousInteractingHamiltonian energy V lam)) := by
  rw [show continuousInteractionPicture energy V =
      NormedSpace.expConj (continuousDiagonalHamiltonian energy)
        (finiteContinuousOperatorAlgEquiv V) from
    funext (continuousInteractionPicture_eq_expConj energy V)]
  simpa only [sub_zero, Dyson.propagator_zero, continuousInteractingHamiltonian] using
    Dyson.propagator_expConj ContinuousLinearMap.norm_id_le (continuousDiagonalHamiltonian energy)
      (finiteContinuousOperatorAlgEquiv V) 0 τ lam

/-- At the thermal endpoint, left multiplication by the inverse free evolution leaves the
interacting Gibbs exponential. -/
theorem continuousDiagonalEvolution_neg_mul_dysonEvolution_eq_exp
    (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (lam : ℂ) :
    continuousDiagonalEvolution energy (-β) *
        Dyson.evolution (continuousInteractionPicture energy V) lam β =
      NormedSpace.exp ((-β) • continuousInteractingHamiltonian energy V lam) := by
  rw [dysonEvolution_eq_ordered_exp energy V β lam]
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
        (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) ∧
      Summable (fun n => ‖lam ^ n • dysonPropagatorCoeff energy V t n‖) := by
  have hV : ContinuousOn (continuousInteractionPicture energy V) (Set.Icc 0 t) :=
    (continuous_continuousInteractionPicture energy V).continuousOn
  have ht' : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  simp only [dysonPropagatorCoeff, finiteContinuousOperator_dysonCoeff_eq_coeff, ← mul_smul_comm]
  constructor
  · rw [← continuousDiagonalEvolution_neg_mul_dysonEvolution_eq_exp energy V t lam]
    exact (Dyson.hasSum_evolution_of_continuousOn ContinuousLinearMap.norm_id_le hV lam ht').mul_left _
  · have hs := Dyson.summable_norm_evolution_of_continuousOn ContinuousLinearMap.norm_id_le hV lam ht'
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)
      (hs.mul_left ‖continuousDiagonalEvolution energy (-t)‖)

end
end Common
end SecondQuantization
