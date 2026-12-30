import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Analysis.Dyson.Series
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteOperatorIntegral
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option linter.style.header false

/-!
# Continuous finite-dimensional realization of the Common Dyson construction

The algebraic Fock operators are transported to Mathlib's continuous endomorphisms on
`FiniteAnalyticFock Config = Config → ℂ` by conjugation. In finite configurations the
trace is preserved, and the coefficientwise operator integral becomes Mathlib's Bochner
interval integral for matrix-coefficient-continuous families.

This is the realization used by the continuous free evolution, interaction picture, and
transport of the algebraic Dyson coefficients to the generic analytic Dyson series. The
algebraic definitions remain authoritative and do not acquire a norm or a finiteness requirement.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Config : Type*} [Fintype Config]

/-! ## Finite operator realization -/

/-- The finite-dimensional normed realization of the algebraic Fock space. -/
abbrev FiniteAnalyticFock (Config : Type*) := Config → ℂ

/-- Continuous endomorphisms of the finite-dimensional analytic Fock realization. -/
abbrev FiniteContinuousOperator (Config : Type*) :=
  FiniteAnalyticFock Config →L[ℂ] FiniteAnalyticFock Config

/-- The canonical finite-support/function linear equivalence for finite `Config`. -/
noncomputable def finiteAnalyticFockEquiv :
    AlgebraicFock Config ≃ₗ[ℂ] FiniteAnalyticFock Config :=
  Finsupp.linearEquivFunOnFinite ℂ ℂ Config

/-- Canonical transport of algebraic Fock endomorphisms to continuous finite-dimensional
operators. -/
noncomputable def finiteContinuousOperatorAlgEquiv :
    (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) ≃ₐ[ℂ]
      FiniteContinuousOperator Config :=
  ((finiteAnalyticFockEquiv (Config := Config)).conjAlgEquiv ℂ).trans
    (Module.End.toContinuousLinearMap (FiniteAnalyticFock Config))

@[simp]
theorem finiteContinuousOperator_equiv_apply
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (x : AlgebraicFock Config) :
    finiteContinuousOperatorAlgEquiv A (finiteAnalyticFockEquiv x) =
      finiteAnalyticFockEquiv (A x) := by
  exact congrArg (fun y => finiteAnalyticFockEquiv (A y))
    (finiteAnalyticFockEquiv.symm_apply_apply x)

/-- The standard coordinate basis vector in the analytic realization. -/
noncomputable def finiteAnalyticBasis (n : Config) : FiniteAnalyticFock Config :=
  Pi.basisFun ℂ Config n

@[simp]
theorem finiteAnalyticFockEquiv_basisState (n : Config) :
    finiteAnalyticFockEquiv (basisState n) = finiteAnalyticBasis n := by
  classical
  rw [finiteAnalyticBasis, Pi.basisFun_apply]
  exact Finsupp.linearEquivFunOnFinite_single ℂ ℂ Config n 1

@[simp]
theorem finiteContinuousOperator_basis_apply
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (m n : Config) :
    finiteContinuousOperatorAlgEquiv A (finiteAnalyticBasis n) m = matrixCoeff A m n := by
  rw [← finiteAnalyticFockEquiv_basisState, finiteContinuousOperator_equiv_apply]
  rfl

theorem finiteDimensionalOperatorTrace_finiteAnalyticBasis (A : FiniteContinuousOperator Config) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace A =
      ∑ n : Config, A (finiteAnalyticBasis n) n := by
  classical
  change LinearMap.trace ℂ (FiniteAnalyticFock Config) A.toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Config)]
  simp [Matrix.trace, finiteAnalyticBasis, Pi.basisFun_apply]

/-- The continuous trace agrees with the algebraic `LinearMap.trace` after transport. -/
theorem finiteDimensionalOperatorTrace_finiteContinuousOperator
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace (finiteContinuousOperatorAlgEquiv A) =
      LinearMap.trace ℂ (AlgebraicFock Config) A := by
  exact LinearMap.trace_map
    ((finiteAnalyticFockEquiv (Config := Config)).conjAlgEquiv ℂ) A

set_option linter.unusedFintypeInType false in
/-- Two continuous finite operators that agree on every standard basis vector are equal. -/
theorem finiteContinuousOperator_ext_basis
    {A B : FiniteContinuousOperator Config}
    (h : ∀ n : Config, A (finiteAnalyticBasis n) = B (finiteAnalyticBasis n)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  exact (Pi.basisFun ℂ Config).ext h

/-- Matrix-coefficient continuity implies continuity of the transported operator-valued family. -/
theorem continuous_finiteContinuousOperator
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hF : ∀ m n : Config, Continuous (fun τ : ℝ => matrixCoeff (F τ) m n)) :
    Continuous (fun τ : ℝ => finiteContinuousOperatorAlgEquiv (F τ)) := by
  classical
  let columns : FiniteContinuousOperator Config ≃L[ℂ] Config → FiniteAnalyticFock Config :=
    ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := FiniteAnalyticFock Config) Config
  have hcol (A : FiniteContinuousOperator Config) (n : Config) :
      columns A n = A (finiteAnalyticBasis n) := by
    simp [columns, finiteAnalyticBasis, ContinuousLinearEquiv.piRing, LinearEquiv.piRing_apply]
  have hcolumns : Continuous (fun τ : ℝ => columns (finiteContinuousOperatorAlgEquiv (F τ))) := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro m
    simpa only [hcol, finiteContinuousOperator_basis_apply] using hF m n
  exact (columns.symm.continuous.comp hcolumns).congr fun τ => columns.symm_apply_apply _

/-- The transported coefficientwise algebraic interval integral equals Mathlib's Bochner interval
integral of the transported continuous-operator family. -/
theorem continuousOperatorIntervalIntegral_eq
    (F : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hF : ∀ m n : Config, Continuous (fun τ : ℝ => matrixCoeff (F τ) m n))
    (a b : ℝ) {S : Config → Finset Config}
    (hS : ∀ t ∈ Set.uIcc a b, ∀ n, (F t (basisState n)).support ⊆ S n) :
    finiteContinuousOperatorAlgEquiv (operatorIntervalIntegralOn S F a b) =
      ∫ τ in a..b, finiteContinuousOperatorAlgEquiv (F τ) := by
  apply finiteContinuousOperator_ext_basis
  intro n
  funext m
  let coeff : FiniteContinuousOperator Config →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj m : FiniteAnalyticFock Config →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ (FiniteAnalyticFock Config) (finiteAnalyticBasis n))
  have hInt := (continuous_finiteContinuousOperator F hF).intervalIntegrable
    (μ := MeasureTheory.volume) a b
  have hm := (hF m n).intervalIntegrable a b (μ := MeasureTheory.volume)
  have hcoeff := (coeff.continuous.comp (continuous_finiteContinuousOperator F hF)).intervalIntegrable
    a b (μ := MeasureTheory.volume)
  rw [finiteContinuousOperator_basis_apply, matrixCoeff_operatorIntervalIntegralOn hS]
  change (∫ τ in a..b, matrixCoeff (F τ) m n) =
    coeff (∫ τ in a..b, finiteContinuousOperatorAlgEquiv (F τ))
  rw [← coeff.intervalIntegral_comp_comm hInt]
  exact intervalIntegral.integral_congr fun τ _ =>
    (finiteContinuousOperator_basis_apply (F τ) m n).symm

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
  rw [continuousDiagonalEvolution, ← finiteAnalyticFockEquiv_basisState,
    finiteContinuousOperator_equiv_apply, diagonalEvolution_basisState, map_smul]

@[simp]
theorem continuousDiagonalEvolution_zero (energy : Config → ℝ) :
    continuousDiagonalEvolution energy 0 = 1 := by
  rw [continuousDiagonalEvolution, diagonalEvolution_zero, map_one]

theorem continuousDiagonalEvolution_add (energy : Config → ℝ) (τ τ' : ℝ) :
    continuousDiagonalEvolution energy τ * continuousDiagonalEvolution energy τ' =
      continuousDiagonalEvolution energy (τ + τ') := by
  simp only [continuousDiagonalEvolution, ← map_mul, diagonalEvolution_add]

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
  change finiteContinuousOperatorAlgEquiv (heisenbergEvolve (diagonalEvolutionEquiv energy) (s + t) V) = _
  rw [← heisenbergEvolve_add, heisenbergEvolve_eq_comp energy s, map_mul, map_mul, ← mul_assoc]
  rfl

/-- The Dyson coefficient on a translated interval is the free
similarity transform of the coefficient on an interval starting at zero. -/
theorem dysonCoeff_continuousInteractionPicture_add (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (s t : ℝ) (n : ℕ) :
    Dyson.coeff (fun u => continuousInteractionPicture energy V (s + u)) n t =
      continuousDiagonalEvolution energy s *
        Dyson.coeff (continuousInteractionPicture energy V) n t *
        continuousDiagonalEvolution energy (-s) := by
  simp only [continuousInteractionPicture_add]
  exact Dyson.coeff_conj _
    ⟨continuousDiagonalEvolution energy s, continuousDiagonalEvolution energy (-s),
      continuousDiagonalEvolution_comp_neg energy s, continuousDiagonalEvolution_neg_comp energy s⟩ n t
    (continuous_continuousInteractionPicture energy V)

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
      have hv := continuous_continuousInteractionPicture energy V
      have hi := (hv.mul (Dyson.continuous_coeff hv n)).intervalIntegrable
        0 τ (μ := MeasureTheory.volume)
      have ht := (continuous_finiteContinuousOperator _
        (continuous_matrixCoeff_interactionPicture_mul_dysonCoeff energy V n)).intervalIntegrable
          0 τ (μ := MeasureTheory.volume)
      rw [dysonCoeff, map_neg, continuousOperatorIntervalIntegral_eq _
        (continuous_matrixCoeff_interactionPicture_mul_dysonCoeff energy V n) 0 τ
        (S := Finsupp.reachableSupport V (n + 1))
        (fun σ _ => support_interactionPicture_mul_dysonCoeff energy V n σ),
        Dyson.coeff_succ _ _ _ (Dyson.Admissible.of_continuousOn
          (continuous_continuousInteractionPicture energy V).continuousOn)]
      simp only [map_mul, ih, continuousInteractionPicture]

end
end Common
end SecondQuantization
