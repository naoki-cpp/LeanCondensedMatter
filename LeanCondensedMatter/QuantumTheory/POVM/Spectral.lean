import LeanCondensedMatter.Analysis.Operator.POVM.DiscreteMeasure
import LeanCondensedMatter.Analysis.Operator.POVM.Moment
import LeanCondensedMatter.QuantumTheory.POVM.SpectralResolution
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

open QuantumTheory ContinuousLinearMap MeasureTheory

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
    (fun m => by
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        b.inner_eq_one, one_smul])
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
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro m
  change ((ofOrthonormalBasis b).toPOVM.firstMoment f).1 (b m) = A.1 (b m)
  rw [hA m]
  have hE (n : M) : (ofOrthonormalBasis b).toPOVM.E n =
      InnerProductSpace.rankOne ℂ (b n) (b n) :=
    PVM.ofEffects_E _ _ _ _ _ n
  simp only [POVM.firstMoment, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, hE, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · rw [b.inner_eq_one, one_smul]
  · intro n _ hn
    rw [b.inner_eq_zero hn, zero_smul, smul_zero]

end PVM

namespace QuantumTheory.Observable

/-- Finite-valued spectral integration is the first moment of the relabeled measurement. -/
theorem spectralOperatorIntegral_eq_firstMoment_map (A : Observable H)
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]
    (g : spectrum ℝ A.1 → M) (hg : Measurable g) (f : M → ℝ)
    (hf : ∀ x, MemLp (f ∘ g) 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    ContinuousLinearMap.spectralOperatorIntegral A (f ∘ g) hf = (A.spectralPVM.toPOVM.map g hg).firstMoment f :=
  (A.spectralPVM_represents_integral (f ∘ g) hf).unique
    ((A.spectralPVM.toPOVM.map g hg).firstMoment_represents f).comp_map

variable [FiniteDimensional ℂ H]

/-- A finite sharp measurement refining the spectral measurement of a self-adjoint operator. -/
noncomputable def eigenbasisPVM (A : Observable H) : PVM H (Fin (Module.finrank ℂ H)) :=
  PVM.ofOrthonormalBasis (A.2.isSymmetric.eigenvectorBasis rfl)

/-- The real measurement value attached to a spectral outcome. -/
noncomputable def spectralValue (A : Observable H) : Fin (Module.finrank ℂ H) → ℝ :=
  A.2.isSymmetric.eigenvalues rfl

/-- The spectral measurement recovers the original self-adjoint operator. -/
theorem eigenbasisPVM_firstMoment (A : Observable H) :
    A.eigenbasisPVM.toPOVM.firstMoment A.spectralValue = A :=
  PVM.firstMoment_ofOrthonormalBasis_eq _ _ A
    (fun m => A.2.isSymmetric.apply_eigenvectorBasis rfl m)

/-- The finite eigenbasis measurement gives the same mean as the general scalar spectral measure. -/
theorem measurementExpectation_eq_discrete (A : Observable H) (ρ : DensityOperator H) :
    A.measurementExpectation ρ =
      A.eigenbasisPVM.toPOVM.measurementExpectation ρ A.spectralValue := by
  rw [A.measurementExpectation_eq_observableExpectation,
    A.eigenbasisPVM.toPOVM.measurementExpectation_eq_observableExpectation ρ
      A.spectralValue _ Integrable.of_finite (A.eigenbasisPVM.toPOVM.firstMoment_represents _),
    A.eigenbasisPVM_firstMoment]

end QuantumTheory.Observable
