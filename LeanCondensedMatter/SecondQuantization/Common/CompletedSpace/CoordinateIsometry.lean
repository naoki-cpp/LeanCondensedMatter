import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option linter.style.header false

/-!
# Coordinate isometries on completed Fock space

Configuration equivalences act on the generic completed Fock space by reindexing coordinates.
Injective configuration maps give isometric zero-extension embeddings, whose bounded adjoints are
the corresponding coordinate pullbacks. Unit-modulus scalar functions act through bounded diagonal
multiplication. The norm-preserving constructions are bundled as linear isometries.

Statistics-specific completed-space operators should specialize these constructions and keep only
their occupation, sign, or other model-specific semantics locally.
-/

namespace SecondQuantization
namespace Common

open scoped ENNReal

noncomputable section

variable {Config Config' : Type*}

private theorem hasSum_norm_extend (f : Config → Config') (hf : Function.Injective f)
    (ψ : CompletedFock Config) :
    HasSum (fun d => ‖Function.extend f ψ 0 d‖ ^ (2 : ℝ≥0∞).toReal)
      (‖ψ‖ ^ (2 : ℝ≥0∞).toReal) := by
  convert (hasSum_extend_zero hf).mpr (lp.hasSum_norm (by norm_num) ψ) using 1
  funext d
  rw [Function.apply_extend (fun z : ℂ => ‖z‖ ^ (2 : ℝ≥0∞).toReal)]
  simp [Function.comp_def]
  rfl

/-- Embed completed amplitudes isometrically by zero-extension along an injective configuration map. -/
noncomputable def completedCoordinateEmbedding
    (f : Config → Config') (hf : Function.Injective f) :
    CompletedFock Config →ₗᵢ[ℂ] CompletedFock Config' where
  toFun ψ := ⟨Function.extend f ψ 0, memℓp_gen (hasSum_norm_extend f hf ψ).summable⟩
  map_add' ψ φ := by
    apply Subtype.ext
    have h := Function.extend_add f ψ φ (0 : Config' → ℂ) 0
    rw [zero_add] at h
    exact h
  map_smul' a ψ := by
    apply Subtype.ext
    have h := Function.extend_smul a f ψ (0 : Config' → ℂ)
    rw [smul_zero] at h
    exact h
  norm_map' ψ := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
    exact (lp.hasSum_norm hp _).unique (hasSum_norm_extend f hf ψ)

@[simp]
theorem completedCoordinateEmbedding_apply
    (f : Config → Config') (hf : Function.Injective f)
    (ψ : CompletedFock Config) (c : Config') :
    completedCoordinateEmbedding f hf ψ c =
      Function.extend f (fun d => ψ d) 0 c :=
  rfl

@[simp]
theorem completedCoordinateEmbedding_basisState
    (f : Config → Config') (hf : Function.Injective f) (c : Config) :
    completedCoordinateEmbedding f hf (completedBasisState c) =
      completedBasisState (f c) := by
  classical
  exact Subtype.ext (hf.extend_single c (1 : ℂ))

/-- Reindex amplitudes by `e`. Basis states move along its inverse. -/
noncomputable def completedReindex (e : Config ≃ Config) :
    CompletedFock Config →ₗᵢ[ℂ] CompletedFock Config :=
  completedCoordinateEmbedding e.symm e.symm.injective

@[simp]
theorem completedReindex_apply (e : Config ≃ Config) (ψ : CompletedFock Config)
    (c : Config) :
    completedReindex e ψ c = ψ (e c) :=
  Equiv.extend_apply (f := e.symm) ψ 0 c

@[simp]
theorem completedReindex_basisState (e : Config ≃ Config) (c : Config) :
    completedReindex e (completedBasisState c) = completedBasisState (e.symm c) :=
  completedCoordinateEmbedding_basisState e.symm e.symm.injective c

/-- Pull completed amplitudes back along an injective configuration map.

This is the Hilbert-space adjoint of zero-extension along that map. -/
noncomputable def completedCoordinatePullback
    (f : Config → Config') (hf : Function.Injective f) :
    CompletedFock Config' →L[ℂ] CompletedFock Config :=
  ContinuousLinearMap.adjoint (completedCoordinateEmbedding f hf).toContinuousLinearMap

@[simp]
theorem completedCoordinatePullback_apply
    (f : Config → Config') (hf : Function.Injective f)
    (ψ : CompletedFock Config') (c : Config) :
    completedCoordinatePullback f hf ψ c = ψ (f c) := by
  rw [← inner_completedBasisState_left c, completedCoordinatePullback,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    completedCoordinateEmbedding_basisState, inner_completedBasisState_left]

/-- A diagonal matrix coefficient is unchanged when an operator is compressed
along an injective coordinate embedding and evaluated on the corresponding basis state. -/
theorem inner_completedBasisState_coordinatePullback_comp
    (f : Config → Config') (hf : Function.Injective f)
    (A : CompletedFock Config' →L[ℂ] CompletedFock Config') (c : Config) :
    inner ℂ (completedBasisState c)
        ((completedCoordinatePullback f hf).comp
          (A.comp (completedCoordinateEmbedding f hf).toContinuousLinearMap)
          (completedBasisState c)) =
      inner ℂ (completedBasisState (f c))
        (A (completedBasisState (f c))) := by
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    inner_completedBasisState_left, completedCoordinatePullback_apply,
    completedCoordinateEmbedding_basisState]

/-- Pulling back a basis state in the image of an injective configuration map
recovers the basis state at its unique preimage. -/
@[simp]
theorem completedCoordinatePullback_basisState_of_image
    (f : Config → Config') (hf : Function.Injective f) (c : Config) :
    completedCoordinatePullback f hf (completedBasisState (f c)) =
      completedBasisState c := by
  rw [← completedCoordinateEmbedding_basisState f hf c]
  exact DFunLike.congr_fun (completedCoordinateEmbedding f hf).adjoint_comp_self
    (completedBasisState c)

/-- Pulling back a basis state outside the image of an injective configuration map
gives zero. -/
@[simp]
theorem completedCoordinatePullback_basisState_of_not_mem
    (f : Config → Config') (hf : Function.Injective f)
    (d : Config') (hd : d ∉ Set.range f) :
    completedCoordinatePullback f hf (completedBasisState d) = 0 := by
  ext c
  rw [completedCoordinatePullback_apply]
  have hne : f c ≠ d := fun h => hd ⟨c, h⟩
  exact completedBasisState_apply_of_ne hne

@[simp]
theorem completedCoordinateEmbedding_adjoint
    (f : Config → Config') (hf : Function.Injective f) :
    ContinuousLinearMap.adjoint
        (completedCoordinateEmbedding f hf).toContinuousLinearMap =
      completedCoordinatePullback f hf :=
  rfl

/-- Coordinatewise multiplication by a unit-modulus complex phase as a linear isometry. -/
noncomputable def completedPhaseMultiplier
    (phase : Config → ℂ) (hphase : ∀ c, ‖phase c‖ = 1) :
    CompletedFock Config →ₗᵢ[ℂ] CompletedFock Config :=
  { (completedBoundedDiagonalOperator phase zero_le_one (fun c => (hphase c).le)).toLinearMap with
    norm_map' := by
      intro ψ
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp ψ]
      congr 1
      exact tsum_congr fun c => by
        change ‖phase c * ψ c‖ ^ _ = _
        rw [norm_mul, hphase, one_mul] }

@[simp]
theorem completedPhaseMultiplier_apply
    (phase : Config → ℂ) (hphase : ∀ c, ‖phase c‖ = 1)
    (ψ : CompletedFock Config) (c : Config) :
    completedPhaseMultiplier phase hphase ψ c = phase c * ψ c :=
  rfl

@[simp]
theorem completedPhaseMultiplier_basisState
    (phase : Config → ℂ) (hphase : ∀ c, ‖phase c‖ = 1) (c : Config) :
    completedPhaseMultiplier phase hphase (completedBasisState c) =
      phase c • completedBasisState c :=
  completedBoundedDiagonalOperator_basisState phase zero_le_one (fun d => (hphase d).le) c

end
end Common
end SecondQuantization
