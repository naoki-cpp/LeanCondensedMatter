import LeanCondensedMatter.QuantumTheory.POVM.PVM
import LeanCondensedMatter.QuantumTheory.POVM.ScalarSpectral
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

open ContinuousLinearMap MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace PVM

/-- The sharp measurement in an orthonormal basis. -/
noncomputable def ofOrthonormalBasis (b : OrthonormalBasis M ℂ H) : PVM H M :=
  PVM.ofEffects (fun m => InnerProductSpace.rankOne ℂ (b m) (b m))
    (fun m => InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b m))
    (fun x => by
      simpa only [InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
        OrthonormalBasis.coe_toHilbertBasis] using b.toHilbertBasis.hasSum_repr x)
    (fun m => InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℂ) (b.orthonormal.1 m))
    (fun m n h => by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        b.inner_eq_zero h, zero_smul])

/-- An eigenbasis measurement with its eigenvalues reconstructs the operator. -/
theorem firstMoment_ofOrthonormalBasis_eq (b : OrthonormalBasis M ℂ H)
    (f : M → ℝ) (A : Observable H)
    (hA : ∀ m, A.1 (b m) = (f m : ℂ) • b m) :
    (ofOrthonormalBasis b).toPOVM.firstMoment f = A := by
  classical
  apply Subtype.ext
  ext x
  simp only [POVM.firstMoment, ofOrthonormalBasis, PVM.ofEffects_E]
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

/-- The real-valued sharp measurement, merging all basis labels with equal eigenvalue. -/
def spectralPVMReal (A : Observable H) : PVM H ℝ :=
  A.spectralPVM.map A.spectralValue (measurable_of_countable _)

/-- The real-valued sharp measurement has the same mean as its eigenbasis refinement. -/
theorem spectralPVMReal_expectation (A : Observable H) (ρ : DensityOperator H) :
    A.spectralPVMReal.toPOVM.measurementExpectation ρ id =
      A.spectralPVM.toPOVM.measurementExpectation ρ A.spectralValue := by
  exact A.spectralPVM.toPOVM.measurementExpectation_map ρ A.spectralValue
    (measurable_of_countable _) id continuous_id.stronglyMeasurable

/-- The spectral measurement recovers the original self-adjoint operator. -/
theorem spectralPVM_firstMoment (A : Observable H) :
    A.spectralPVM.toPOVM.firstMoment A.spectralValue = A :=
  PVM.firstMoment_ofOrthonormalBasis_eq _ _ A
    (fun m => A.2.isSymmetric.apply_eigenvectorBasis rfl m)

/-- The finite eigenbasis measurement gives the same mean as the general scalar spectral measure. -/
theorem measurementExpectation_eq_discrete (A : Observable H) (ρ : DensityOperator H) :
    A.measurementExpectation ρ =
      A.spectralPVM.toPOVM.measurementExpectation ρ A.spectralValue := by
  rw [A.measurementExpectation_eq_observableExpectation]
  apply Complex.ofReal_injective
  rw [← ρ.expectation_observable A,
    ← POVM.expectation_firstMoment, spectralPVM_firstMoment]

end Observable

end QuantumTheory
