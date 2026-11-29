import LeanCondensedMatter.QuantumTheory.POVM.PVM
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite-dimensional sharp measurements

A self-adjoint operator admits a rank-one PVM in an orthonormal eigenbasis. Repeated
eigenvalues are allowed: outcomes are basis labels and the measured real value is the
corresponding eigenvalue. This is a refinement of the spectral measurement, not a
claim of uniqueness of the labeled PVM.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [Fintype M]

namespace PVM

/-- The sharp measurement in an orthonormal basis. -/
noncomputable def ofOrthonormalBasis (b : OrthonormalBasis M ℂ H) : PVM H M where
  E m := InnerProductSpace.rankOne ℂ (b m) (b m)
  pos m := InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b m)
  hasSum_apply x := by
    simpa only [InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
      OrthonormalBasis.coe_toHilbertBasis] using b.toHilbertBasis.hasSum_repr x
  idempotent m := by
    ext x
    change InnerProductSpace.rankOne ℂ (b m) (b m)
      (InnerProductSpace.rankOne ℂ (b m) (b m) x) =
        InnerProductSpace.rankOne ℂ (b m) (b m) x
    simp [InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 m]
  orthogonal m n h := by
    ext x
    change InnerProductSpace.rankOne ℂ (b m) (b m)
      (InnerProductSpace.rankOne ℂ (b n) (b n) x) = 0
    simp [InnerProductSpace.rankOne_apply, inner_smul_right, b.inner_eq_zero h]

/-- An eigenbasis measurement with its eigenvalues reconstructs the operator. -/
theorem firstMoment_ofOrthonormalBasis_eq (b : OrthonormalBasis M ℂ H)
    (f : M → ℝ) (A : Observable H)
    (hA : ∀ m, A.1 (b m) = (f m : ℂ) • b m) :
    (ofOrthonormalBasis b).toPOVM.firstMoment f = A.1 := by
  classical
  ext x
  change (∑ m, (f m : ℂ) • InnerProductSpace.rankOne ℂ (b m) (b m)) x = A.1 x
  calc
    _ = ∑ m, (f m : ℂ) • (inner ℂ (b m) x • b m) := by
      simp [InnerProductSpace.rankOne_apply]
    _ = ∑ m, inner ℂ (b m) x • A.1 (b m) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [hA, smul_smul, smul_smul, mul_comm]
    _ = A.1 x := by
      simpa only [map_sum, map_smul] using
        congrArg (fun y : H => A.1 y) (b.sum_repr' x)

end PVM

namespace Observable

variable [FiniteDimensional ℂ H]

/-- A finite sharp measurement refining the spectral measurement of a self-adjoint operator. -/
noncomputable def spectralPVM (A : Observable H) : PVM H (Fin (Module.finrank ℂ H)) :=
  PVM.ofOrthonormalBasis (A.2.isSymmetric.eigenvectorBasis rfl)

/-- The real measurement value attached to a spectral outcome. -/
noncomputable def spectralValue (A : Observable H) : Fin (Module.finrank ℂ H) → ℝ :=
  A.2.isSymmetric.eigenvalues rfl

/-- The spectral measurement recovers the original self-adjoint operator. -/
theorem spectralPVM_firstMoment (A : Observable H) :
    A.spectralPVM.toPOVM.firstMoment A.spectralValue = A.1 :=
  PVM.firstMoment_ofOrthonormalBasis_eq _ _ A
    (fun m => A.2.isSymmetric.apply_eigenvectorBasis rfl m)

/-- The expectation of an observable, defined as the mean of its spectral measurement outcomes. -/
noncomputable def measurementExpectation (A : Observable H) (ρ : DensityOperator H) : ℝ :=
  A.spectralPVM.toPOVM.measurementExpectation ρ A.spectralValue

/-- The measurement-based expectation recovers the analytic real trace expectation. -/
theorem measurementExpectation_eq_observableExpectation (A : Observable H)
    (ρ : DensityOperator H) :
    A.measurementExpectation ρ = ρ.observableExpectation A := by
  apply Complex.ofReal_injective
  rw [← ρ.expectation_observable A]
  unfold measurementExpectation
  rw [← POVM.expectation_firstMoment, spectralPVM_firstMoment]

end Observable

end QuantumTheory
