import LeanCondensedMatter.Math.OperatorTheory.Spectral.Integral
import LeanCondensedMatter.Math.OperatorTheory.POVM.Moment
import LeanCondensedMatter.Math.OperatorTheory.POVM.DiscreteMeasure
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RingTheory.Idempotents

/-!
# Spectral projection-valued measures

The spectral projections of a bounded self-adjoint operator form a normalized PVM.
Spectral integration agrees with first moments and continuous functional calculus.
In finite dimensions, orthonormal eigenbasis PVMs refine the canonical spectral PVM.
-/

noncomputable section

namespace ContinuousLinearMap

open MeasureTheory
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized spectral POVM constructed without any eigenbasis assumption. -/
private def spectralPOVM (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : POVM H (spectrum ℝ A.1) where
  vectorMeasure := ContinuousLinearMap.vectorSpectralMeasure A
  vectorMeasure_univ := ContinuousLinearMap.vectorSpectralMeasure_univ A
  eventLinear s hs := (ContinuousLinearMap.spectralEvent A s hs).1.toLinearMap
  eventLinear_diagonal s hs x := by
    change inner ℂ ((ContinuousLinearMap.spectralEvent A s hs).1 x) x = _
    rw [← coe_diagonalExpectationValue _ (ContinuousLinearMap.spectralEvent A s hs).2,
      ContinuousLinearMap.spectralEvent_diagonal A s hs x]

private theorem spectralPOVM_effect (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : (spectralPOVM A).effect s = (ContinuousLinearMap.spectralEvent A s hs).1 := by
  ext x
  rw [(spectralPOVM A).effect_apply s hs]
  rfl

/-- Spectral projections multiply by intersection of measurable events. -/
def spectralPVM (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : PVM H (spectrum ℝ A.1) where
  toPOVM := spectralPOVM A
  effect_inter s t hs ht := by
    rw [spectralPOVM_effect A s hs, spectralPOVM_effect A t ht,
      spectralPOVM_effect A (s ∩ t) (hs.inter ht)]
    exact ContinuousLinearMap.spectralEvent_mul A s t hs ht

/-- The spectral measurement on the real line, rather than its spectrum subtype. -/
def spectralPVMReal (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : PVM H ℝ :=
  (spectralPVM A).map Subtype.val measurable_subtype_coe

/-- All everywhere square-integrable spectral functions have their operator-integral
representation in the canonical sharp measurement. -/
theorem spectralPVM_represents_integral (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment f (ContinuousLinearMap.spectralOperatorIntegral A f hf) :=
  fun x => ⟨MemLp.integrable (by norm_num) (hf x), (ContinuousLinearMap.spectralOperatorIntegral_diagonal A f hf x).symm⟩

/-- Continuous functional calculus represents the corresponding spectral integral. -/
theorem spectralPVM_represents_continuous (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    (f : C_c(spectrum ℝ A.1, ℝ)) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment (fun x => f x)
      ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ := by
  intro x
  refine ⟨f.1.2.integrable_of_hasCompactSupport f.2, ?_⟩
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right]
  exact ContinuousLinearMap.integral_vectorSpectralMeasure A x f

/-- Continuous functions recover the original continuous functional calculus. -/
theorem spectralOperatorIntegral_continuous (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : C(spectrum ℝ A.1, ℝ))
    (hf : ∀ x, MemLp f 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    (ContinuousLinearMap.spectralOperatorIntegral A f hf).1 = cfcHom A.2 f :=
  congrArg Subtype.val ((spectralPVM_represents_integral A f hf).unique
    (spectralPVM_represents_continuous A ⟨f, HasCompactSupport.of_compactSpace f⟩))

/-- Every bounded self-adjoint observable is represented by the first moment of its PVM. -/
theorem spectralPVM_represents (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) :
    (spectralPVM A).toPOVM.RepresentsFirstMoment Subtype.val A := by
  let f : C_c(spectrum ℝ A.1, ℝ) :=
    ⟨(ContinuousMap.id ℝ).restrict (spectrum ℝ A.1), HasCompactSupport.of_compactSpace _⟩
  have h := spectralPVM_represents_continuous A f
  rwa [show (⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩ :
    { T : H →L[ℂ] H // IsSelfAdjoint T }) = A from Subtype.ext (cfcHom_id A.2)] at h

/-- Finite-valued spectral integration is the first moment of the relabeled measurement. -/
theorem spectralOperatorIntegral_eq_firstMoment_map (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]
    (g : spectrum ℝ A.1 → M) (hg : Measurable g) (f : M → ℝ)
    (hf : ∀ x, MemLp (f ∘ g) 2 (ContinuousLinearMap.vectorSpectralMeasure A x)) :
    ContinuousLinearMap.spectralOperatorIntegral A (f ∘ g) hf = ((spectralPVM A).toPOVM.map g hg).firstMoment f :=
  (spectralPVM_represents_integral A (f ∘ g) hf).unique
    ((POVM.RepresentsFirstMoment.map_iff hg Measurable.of_discrete.stronglyMeasurable).mp
      (((spectralPVM A).toPOVM.map g hg).firstMoment_represents f))


end ContinuousLinearMap

/-! ## Finite eigenbasis refinements -/

open ContinuousLinearMap MeasureTheory
open scoped CompactlySupported

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace PVM

/-- The sharp measurement in an orthonormal basis. Relabeling by eigenvalues below
merges rank-one outcomes with equal eigenvalues into one spectral outcome. This is the
probability-side distinction in [Lüders, §2, Eqs. (1)–(3)](https://arxiv.org/pdf/quant-ph/0403007#page=2);
no state update is asserted. -/
noncomputable def ofOrthonormalBasis (b : OrthonormalBasis M ℂ H) : PVM H M :=
  PVM.ofEffects (fun m => InnerProductSpace.rankOne ℂ (b m) (b m))
    (fun m => InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b m))
    (fun x => by
      simpa only [InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
        OrthonormalBasis.coe_toHilbertBasis] using b.toHilbertBasis.hasSum_repr x)
    (by
      classical
      refine OrthogonalIdempotents.iff_mul_eq.mpr fun m n => ?_
      rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        b.inner_eq_ite, ite_smul, one_smul, zero_smul]
      by_cases h : m = n <;> simp [h])

/-- An eigenbasis measurement with its eigenvalues reconstructs the operator. -/
theorem firstMoment_ofOrthonormalBasis_eq (b : OrthonormalBasis M ℂ H)
    (f : M → ℝ) (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    (hA : ∀ m, A.1 (b m) = (f m : ℂ) • b m) :
    (ofOrthonormalBasis b).toPOVM.firstMoment f = A := by
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro m
  change ((ofOrthonormalBasis b).toPOVM.firstMoment f).1 (b m) = A.1 (b m)
  have hm : (ofOrthonormalBasis b).toPOVM.E m (b m) = b m := by
    simp [ofOrthonormalBasis, InnerProductSpace.rankOne_apply]
  simpa only [mul_apply_eq_comp, smul_apply, hm, hA m] using
    congrArg (fun T : H →L[ℂ] H => T (b m)) ((ofOrthonormalBasis b).firstMoment_mul_effect f m)

end PVM

namespace ContinuousLinearMap

variable [FiniteDimensional ℂ H]

/-- A finite sharp measurement refining the spectral measurement of a self-adjoint operator. -/
noncomputable def eigenbasisPVM (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    : PVM H (Fin (Module.finrank ℂ H)) :=
  PVM.ofOrthonormalBasis (A.2.isSymmetric.eigenvectorBasis rfl)

/-- The real measurement value attached to a spectral outcome. -/
noncomputable def spectralValue (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) : Fin (Module.finrank ℂ H) → ℝ :=
  A.2.isSymmetric.eigenvalues rfl

/-- The spectral measurement recovers the original self-adjoint operator. -/
theorem eigenbasisPVM_firstMoment (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) :
    (eigenbasisPVM A).toPOVM.firstMoment (spectralValue A) = A :=
  PVM.firstMoment_ofOrthonormalBasis_eq _ _ A
    (fun m => A.2.isSymmetric.apply_eigenvectorBasis rfl m)

/-- Each eigenvalue, regarded as a point of the real spectrum. -/
def spectralPoint (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    (m : Fin (Module.finrank ℂ H)) : spectrum ℝ A.1 :=
  ⟨spectralValue A m, by
    apply spectrum.of_algebraMap_mem ℂ
    rw [ContinuousLinearMap.spectrum_eq]
    exact (A.2.isSymmetric.hasEigenvalue_eigenvalues rfl m).mem_spectrum⟩

/-- Relabeling the eigenbasis by eigenvalue gives the spectral PVM, even with degeneracies. -/
theorem eigenbasisPVM_map_spectralPoint (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) :
    (eigenbasisPVM A).map (spectralPoint A) Measurable.of_discrete = spectralPVM A := by
  apply PVM.ext
  refine POVM.eq_of_common_firstMoments _ _ (fun _ => inferInstance)
    (fun _ => inferInstance)
    (fun f => ⟨cfcHom A.2 f.toContinuousMap, cfcHom_predicate A.2 f.toContinuousMap⟩)
    ?_ ?_
  · intro f
    let B : { T : H →L[ℂ] H // IsSelfAdjoint T } := ⟨cfcHom A.2 f.toContinuousMap,
      cfcHom_predicate A.2 f.toContinuousMap⟩
    have hB : (eigenbasisPVM A).toPOVM.firstMoment (fun m => f (spectralPoint A m)) = B :=
      PVM.firstMoment_ofOrthonormalBasis_eq _ _ B (fun m =>
        cfcHom_apply_eigenvector A.2 (spectralPoint A m)
          (A.2.isSymmetric.apply_eigenvectorBasis rfl m) f.toContinuousMap)
    apply (POVM.RepresentsFirstMoment.map_iff Measurable.of_discrete f.1.2.stronglyMeasurable).mpr
    change (eigenbasisPVM A).toPOVM.RepresentsFirstMoment (fun m => f (spectralPoint A m)) B
    rw [← hB]
    exact (eigenbasisPVM A).toPOVM.firstMoment_represents _
  · exact spectralPVM_represents_continuous A

end ContinuousLinearMap
