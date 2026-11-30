import LeanCondensedMatter.Analysis.FunctionalCalculus.CFC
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
open scoped CompactlySupported

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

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
  simp only [POVM.firstMoment, sum_apply,
    smul_apply, hE, InnerProductSpace.rankOne_apply]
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

/-- Each eigenvalue, regarded as a point of the real spectrum. -/
def spectralPoint (A : Observable H) (m : Fin (Module.finrank ℂ H)) : spectrum ℝ A.1 :=
  ⟨A.spectralValue m, by
    apply spectrum.of_algebraMap_mem ℂ
    rw [ContinuousLinearMap.spectrum_eq]
    exact (A.2.isSymmetric.hasEigenvalue_eigenvalues rfl m).mem_spectrum⟩

/-- Relabeling an eigenbasis measurement by its spectral points recovers the canonical
vector spectral measure, including when distinct eigenvectors share an eigenvalue. -/
theorem eigenbasisPVM_vectorMeasure_map (A : Observable H) (x : H) :
    Measure.map A.spectralPoint (A.eigenbasisPVM.toPOVM.vectorMeasure x) =
      A.spectralPVM.toPOVM.vectorMeasure x := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let B : Observable H := ⟨cfcHom A.2 f.toContinuousMap,
    cfcHom_predicate A.2 f.toContinuousMap⟩
  have hB : A.eigenbasisPVM.toPOVM.firstMoment (fun m => f (A.spectralPoint m)) = B :=
    PVM.firstMoment_ofOrthonormalBasis_eq _ _ B (fun m =>
      cfcHom_apply_eigenvector A.2 (A.spectralPoint m)
        (A.2.isSymmetric.apply_eigenvectorBasis rfl m) f.toContinuousMap)
  have h := A.eigenbasisPVM.toPOVM.firstMoment_represents (fun m => f (A.spectralPoint m))
  rw [hB] at h
  exact (integral_map (Measurable.of_discrete (f := A.spectralPoint)).aemeasurable
    (show AEStronglyMeasurable (fun t => f t)
        (Measure.map A.spectralPoint (A.eigenbasisPVM.toPOVM.vectorMeasure x)) from
      f.1.2.aestronglyMeasurable)).trans
    (((h x).2).trans (A.spectralPVM_represents_continuous f x).2.symm)

/-- The relabeled finite PVM has exactly the canonical spectral event operators. -/
theorem eigenbasisPVM_map_effect (A : Observable H) (s : Set (spectrum ℝ A.1)) :
    (A.eigenbasisPVM.map A.spectralPoint Measurable.of_discrete).effect s =
      A.spectralPVM.effect s :=
  POVM.effect_eq_of_vectorMeasure_eq _ _ A.eigenbasisPVM_vectorMeasure_map s

/-- The entire Born distribution agrees after merging equal eigenvalue labels. -/
theorem eigenbasisPVM_bornMeasure_map (A : Observable H) (ρ : DensityOperator H) :
    Measure.map A.spectralPoint (bornMeasure A.eigenbasisPVM.toPOVM ρ) =
      A.spectralMeasure ρ := by
  rw [← bornMeasure_map _ ρ _ Measurable.of_discrete]
  unfold bornMeasure
  apply congrArg Measure.sum
  funext a
  exact congrArg (fun μ : Measure (spectrum ℝ A.1) => ENNReal.ofReal a.1.1 • μ)
    (A.eigenbasisPVM_vectorMeasure_map (eigenvectorFamily ρ.spectralTraceClass.compact a))

/-- The finite eigenbasis measurement gives the same mean as the general scalar spectral measure. -/
theorem measurementExpectation_eq_discrete (A : Observable H) (ρ : DensityOperator H) :
    A.measurementExpectation ρ =
      QuantumTheory.measurementExpectation A.eigenbasisPVM.toPOVM ρ A.spectralValue := by
  change (∫ t, (t : ℝ) ∂A.spectralMeasure ρ) = _
  rw [← A.eigenbasisPVM_bornMeasure_map ρ,
    integral_map (Measurable.of_discrete (f := A.spectralPoint)).aemeasurable
      continuous_subtype_val.aestronglyMeasurable]
  rfl

end QuantumTheory.Observable
