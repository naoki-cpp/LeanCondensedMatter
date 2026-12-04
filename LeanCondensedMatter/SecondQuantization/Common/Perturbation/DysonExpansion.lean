import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.Math.Analysis.Calculus.FinsuppIntegral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Finite-order Dyson coefficients

For a basis-diagonal free energy and an algebraic interaction, every finite Dyson order reaches only
finitely many configurations from a fixed basis state. This finite reachable support defines the
statistics-independent recursion

`D₀(τ) = id`,  `Dₙ₊₁(τ) = -∫ σ in 0..τ, V_I(σ) ∘ Dₙ(σ)`

coefficientwise on arbitrary configuration types.

The construction is algebraic and finite-order. It does not assume boundedness, completed-space
Bochner integrability, convergence of the infinite Dyson series, or identification with an operator
exponential. For finite configuration types, the same coefficients satisfy the coefficientwise
operator-integral equation.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- Applying an interaction-picture insertion to a vector supported at one reachable order produces
only configurations reachable at the next order. -/
theorem support_interactionPicture_apply_subset_reachableSupport_succ
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (order : ℕ) (n : Config) (x : AlgebraicFock Config)
    (hx : x.support ⊆ Finsupp.reachableSupport V order n) :
    (interactionPicture energy V τ x).support ⊆ Finsupp.reachableSupport V (order + 1) n :=
  Finsupp.support_apply_subset_reachableSupport_succ (interactionPicture energy V τ) V
    (support_interactionPicture_basisState_subset energy V τ) order n x hx

private noncomputable def dysonBasis (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ℕ → ℝ → Config → AlgebraicFock Config
  | 0, _, n => basisState n
  | order + 1, τ, n =>
      - Finsupp.finiteSupportIntervalIntegral (Finsupp.reachableSupport V (order + 1) n)
          (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n)) 0 τ

private theorem support_dysonBasis_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ∀ order τ n, (dysonBasis energy V order τ n).support ⊆ Finsupp.reachableSupport V order n := by
  intro order
  induction order with
  | zero =>
      intro τ n
      simp [dysonBasis, basisState, Finsupp.reachableSupport]
  | succ order ih =>
      intro τ n
      simp only [dysonBasis]
      simpa using Finsupp.support_finiteSupportIntervalIntegral_subset
        (Finsupp.reachableSupport V (order + 1) n)
        (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n))
        0 τ

/-- The canonical finite-order Dyson coefficient on an arbitrary configuration type. -/
noncomputable def dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (τ : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.lift (AlgebraicFock Config) ℂ Config (dysonBasis energy V order τ)

private theorem dysonCoeff_basisState (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    dysonCoeff energy V order τ (basisState n) = dysonBasis energy V order τ n := by
  change Finsupp.lift _ ℂ _ (dysonBasis energy V order τ) (Finsupp.single n 1) = _
  simp [Finsupp.lift_apply, Finsupp.sum_single_index]

@[simp]
theorem dysonCoeff_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    dysonCoeff energy V 0 τ = LinearMap.id := by
  apply linearMap_ext_basisState
  intro n
  simp [dysonCoeff_basisState, dysonBasis]

/-- Matrix-coordinate form of the recursive Dyson equation on a basis input. -/
theorem dysonCoeff_succ_basisState_apply (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (m n : Config) :
    dysonCoeff energy V (order + 1) τ (basisState n) m =
      - ∫ σ in (0 : ℝ)..τ,
          interactionPicture energy V σ
            (dysonCoeff energy V order σ (basisState n)) m := by
  simp only [dysonCoeff_basisState]
  simp only [dysonBasis]
  change - Finsupp.finiteSupportIntervalIntegral (Finsupp.reachableSupport V (order + 1) n)
      (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n))
      0 τ m = _
  rw [Finsupp.finiteSupportIntervalIntegral_apply]
  intro σ
  exact support_interactionPicture_apply_subset_reachableSupport_succ energy V σ order n
    (dysonBasis energy V order σ n)
    (support_dysonBasis_subset_reachableSupport energy V order σ n)

/-- Every finite-order operator column is supported in the corresponding reachable set. -/
theorem support_dysonCoeff_basisState_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    (dysonCoeff energy V order τ (basisState n)).support ⊆ Finsupp.reachableSupport V order n := by
  rw [dysonCoeff_basisState]
  exact support_dysonBasis_subset_reachableSupport energy V order τ n

/-- Every matrix coefficient of a finite-order Dyson coefficient is continuous in imaginary time,
without requiring a finite ambient configuration type. -/
theorem continuous_matrixCoeff_dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V order τ) m n) := by
  change Continuous (fun τ : ℝ => dysonCoeff energy V order τ (basisState n) m)
  induction order generalizing m n with
  | zero =>
      simp only [dysonCoeff_zero, LinearMap.id_apply]
      exact continuous_const
  | succ order ih =>
      simp only [dysonCoeff_succ_basisState_apply]
      have hcont : Continuous (fun σ : ℝ =>
          interactionPicture energy V σ
            (dysonCoeff energy V order σ (basisState n)) m) := by
        let S := Finsupp.reachableSupport V order n
        have heq : (fun σ : ℝ => interactionPicture energy V σ
              (dysonCoeff energy V order σ (basisState n)) m) =
            (fun σ : ℝ => ∑ k ∈ S,
              matrixCoeff (interactionPicture energy V σ) m k *
                dysonCoeff energy V order σ (basisState n) k) := by
          funext σ
          exact Finsupp.linearMap_apply_eq_finsetSum_of_support_subset
            (interactionPicture energy V σ)
            (dysonCoeff energy V order σ (basisState n)) S
            (support_dysonCoeff_basisState_subset_reachableSupport energy V order σ n) m
        rw [heq]
        exact continuous_finsetSum S fun k _ =>
          (continuous_matrixCoeff_interactionPicture energy V m k).mul (ih k n)
      exact (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).neg

end Common
end SecondQuantization
