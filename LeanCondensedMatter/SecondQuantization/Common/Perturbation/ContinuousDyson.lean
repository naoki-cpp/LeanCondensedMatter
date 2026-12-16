import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Analysis.Dyson.Series
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteOperatorIntegral
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.FiniteAnalyticBridge
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion

set_option linter.style.header false

/-!
# Continuous finite-dimensional realization of the Common Dyson construction

This module promotes the statistics-independent finite-configuration operators to Mathlib's
normed continuous-operator algebra on `FiniteAnalyticFock Config = Config → ℂ`.

The algebraic definitions remain authoritative. The continuous free evolution and
interaction-picture operators are transported from their algebraic counterparts. For finite
configurations, the generic analytic Dyson coefficient agrees with the transported algebraic
coefficient via `continuousOperatorIntervalIntegral_eq`.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*} [Fintype Config]

/-! ## Continuous free evolution and interaction picture -/

/-- The transported continuous realization of `diagonalEvolution`. -/
noncomputable def continuousDiagonalEvolution (energy : Config → ℝ) (τ : ℝ) :
    FiniteContinuousOperator Config :=
  finiteContinuousOperatorAlgEquiv (diagonalEvolution energy τ)

/-- The continuous realization of the basis-diagonal free Hamiltonian. -/
noncomputable def continuousDiagonalHamiltonian (energy : Config → ℝ) :
    FiniteContinuousOperator Config :=
  finiteContinuousOperatorAlgEquiv (Finsupp.diagonalOperator fun c => (energy c : ℂ))

/-- The interacting Hamiltonian `H₀ + λV` in the finite continuous-operator algebra. -/
noncomputable def continuousInteractingHamiltonian (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (lam : ℂ) :
    FiniteContinuousOperator Config :=
  continuousDiagonalHamiltonian energy + lam • finiteContinuousOperatorAlgEquiv V

@[simp]
theorem continuousDiagonalEvolution_basis_apply (energy : Config → ℝ) (τ : ℝ)
    (n : Config) :
    continuousDiagonalEvolution energy τ (finiteAnalyticBasis n) =
      Complex.exp ((τ * energy n : ℝ) : ℂ) • finiteAnalyticBasis n := by
  calc
    continuousDiagonalEvolution energy τ (finiteAnalyticBasis n) =
        finiteAnalyticFockEquiv
          (diagonalEvolution energy τ (basisState n)) := by
      rw [continuousDiagonalEvolution, ← finiteAnalyticFockEquiv_basisState,
        finiteContinuousOperator_equiv_apply]
    _ = Complex.exp ((τ * energy n : ℝ) : ℂ) • finiteAnalyticBasis n := by
      rw [diagonalEvolution_basisState, map_smul, finiteAnalyticFockEquiv_basisState]

@[simp]
theorem continuousDiagonalEvolution_zero (energy : Config → ℝ) :
    continuousDiagonalEvolution energy 0 = 1 := by
  rw [continuousDiagonalEvolution, diagonalEvolution_zero, map_one]

theorem continuousDiagonalEvolution_add (energy : Config → ℝ) (τ τ' : ℝ) :
    continuousDiagonalEvolution energy τ * continuousDiagonalEvolution energy τ' =
      continuousDiagonalEvolution energy (τ + τ') := by
  simp only [continuousDiagonalEvolution]
  rw [← map_mul, diagonalEvolution_add]

@[simp]
theorem continuousDiagonalEvolution_comp_neg (energy : Config → ℝ) (τ : ℝ) :
    continuousDiagonalEvolution energy τ * continuousDiagonalEvolution energy (-τ) = 1 := by
  rw [continuousDiagonalEvolution_add, add_neg_cancel, continuousDiagonalEvolution_zero]

@[simp]
theorem continuousDiagonalEvolution_neg_comp (energy : Config → ℝ) (τ : ℝ) :
    continuousDiagonalEvolution energy (-τ) * continuousDiagonalEvolution energy τ = 1 := by
  rw [continuousDiagonalEvolution_add, neg_add_cancel, continuousDiagonalEvolution_zero]

/-- The transported continuous interaction-picture operator. -/
noncomputable def continuousInteractionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    FiniteContinuousOperator Config :=
  finiteContinuousOperatorAlgEquiv (interactionPicture energy V τ)

/-- The continuous interaction-picture family is continuous in imaginary time. -/
theorem continuous_continuousInteractionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    Continuous (continuousInteractionPicture energy V) := by
  apply continuous_finiteContinuousOperator
  intro m n
  exact continuous_matrixCoeff_interactionPicture energy V m n

/-- Continuous interaction-picture conjugation is composition by the transported free
 evolutions. -/
theorem continuousInteractionPicture_eq_conj (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    continuousInteractionPicture energy V τ =
      continuousDiagonalEvolution energy τ *
        (finiteContinuousOperatorAlgEquiv V * continuousDiagonalEvolution energy (-τ)) := by
  simp only [continuousInteractionPicture, interactionPicture, heisenbergEvolve_eq_comp,
    continuousDiagonalEvolution, map_mul]

/-- Translating the interaction-picture time conjugates the interaction by
the free evolution at the shift. -/
theorem continuousInteractionPicture_add (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (s t : ℝ) :
    continuousInteractionPicture energy V (s + t) =
      continuousDiagonalEvolution energy s * continuousInteractionPicture energy V t *
        continuousDiagonalEvolution energy (-s) := by
  simp only [continuousInteractionPicture_eq_conj]
  rw [← continuousDiagonalEvolution_add energy s t,
    show -(s + t) = -t + -s by ring,
    ← continuousDiagonalEvolution_add energy (-t) (-s)]
  simp only [mul_assoc]

/-- The Dyson coefficient on a translated interval is the free
similarity transform of the coefficient on an interval starting at zero. -/
theorem dysonCoeff_continuousInteractionPicture_add (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (s t : ℝ) (n : ℕ) :
    Dyson.coeff (fun u => continuousInteractionPicture energy V (s + u)) n t =
      continuousDiagonalEvolution energy s *
        Dyson.coeff (continuousInteractionPicture energy V) n t *
        continuousDiagonalEvolution energy (-s) := by
  rw [show (fun u => continuousInteractionPicture energy V (s + u)) =
      (fun u => continuousDiagonalEvolution energy s * continuousInteractionPicture energy V u *
        continuousDiagonalEvolution energy (-s)) from
          funext (continuousInteractionPicture_add energy V s)]
  exact Dyson.coeff_conj _ (continuous_continuousInteractionPicture energy V)
    _ _ (continuousDiagonalEvolution_comp_neg energy s)
    (continuousDiagonalEvolution_neg_comp energy s) n t

/-! ## Finite-configuration Dyson coefficient bridge -/

/-- On finite configurations, the algebraic Dyson coefficient transported to the
continuous-operator algebra is the generic analytic Dyson coefficient. The algebraic
coefficient remains the canonical construction for arbitrary configuration types. -/
theorem finiteContinuousOperator_dysonCoeff_eq_coeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (n : ℕ) (τ : ℝ) :
    finiteContinuousOperatorAlgEquiv (dysonCoeff energy V n τ) =
      Dyson.coeff (continuousInteractionPicture energy V) n τ := by
  induction n generalizing τ with
  | zero =>
      rw [dysonCoeff_zero, ← Module.End.one_eq_id, map_one, Dyson.coeff_zero]
  | succ n ih =>
      have hcoeff : ∀ m n' : Config, Continuous (fun σ : ℝ =>
          matrixCoeff (interactionPicture energy V σ * dysonCoeff energy V n σ) m n') := by
        intro m n'
        simp only [matrixCoeff_comp]
        exact continuous_finsetSum _ fun k _ =>
          (continuous_matrixCoeff_interactionPicture energy V m k).mul
            (continuous_matrixCoeff_dysonCoeff energy V n k n')
      have hrec : dysonCoeff energy V (n + 1) τ =
          - operatorIntervalIntegral
              (fun σ => interactionPicture energy V σ * dysonCoeff energy V n σ) 0 τ := by
        apply matrixCoeff_ext
        intro m n'
        change dysonCoeff energy V (n + 1) τ (basisState n') m =
          matrixCoeff
            (- operatorIntervalIntegral
              (fun σ => interactionPicture energy V σ * dysonCoeff energy V n σ) 0 τ) m n'
        rw [dysonCoeff_succ_basisState_apply]
        simp only [← matrixCoeffLinear_apply, map_neg]
        rw [matrixCoeffLinear_apply, matrixCoeff_operatorIntervalIntegral]
        congr 1
      rw [hrec, map_neg,
        continuousOperatorIntervalIntegral_eq _ hcoeff, Dyson.coeff_succ]
      apply congrArg Neg.neg
      apply intervalIntegral.integral_congr
      intro σ _
      change
        finiteContinuousOperatorAlgEquiv
            (interactionPicture energy V σ * dysonCoeff energy V n σ) =
          continuousInteractionPicture energy V σ *
            Dyson.coeff (continuousInteractionPicture energy V) n σ
      rw [← ih σ]
      exact map_mul (finiteContinuousOperatorAlgEquiv (Config := Config))
        (interactionPicture energy V σ) (dysonCoeff energy V n σ)

end
end Common
end SecondQuantization
