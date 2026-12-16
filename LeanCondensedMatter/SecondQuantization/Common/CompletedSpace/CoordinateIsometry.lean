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

variable {Config : Type*}

private noncomputable def completedReindexLinear (e : Config ≃ Config) :
    CompletedFock Config →ₗ[ℂ] CompletedFock Config where
  toFun ψ := by
    refine ⟨fun c => ψ (e c), ?_⟩
    apply memℓp_gen
    have hψ := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [Function.comp_def] using hψ.comp_injective e.injective
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindex completed Fock amplitudes along a configuration equivalence. -/
noncomputable def completedReindex (e : Config ≃ Config) :
    CompletedFock Config →ₗᵢ[ℂ] CompletedFock Config :=
  { completedReindexLinear e with
    norm_map' := by
      intro ψ
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp ψ]
      congr 1
      exact e.tsum_eq (fun c => ‖ψ c‖ ^ (2 : ℝ≥0∞).toReal) }

@[simp]
theorem completedReindex_apply (e : Config ≃ Config) (ψ : CompletedFock Config)
    (c : Config) :
    completedReindex e ψ c = ψ (e c) :=
  rfl

@[simp]
theorem completedReindex_basisState (e : Config ≃ Config) (c : Config) :
    completedReindex e (completedBasisState c) = completedBasisState (e.symm c) := by
  classical
  ext d
  simp [completedBasisState, lp.single_apply, Pi.single_apply, e.eq_symm_apply]

variable {Config' : Type*}

/-- Zero-extension of completed amplitudes along an injective configuration map. -/
private noncomputable def completedCoordinateEmbeddingLinear
    (f : Config → Config') (hf : Function.Injective f) :
    CompletedFock Config →ₗ[ℂ] CompletedFock Config' where
  toFun ψ := by
    refine ⟨Function.extend f (fun c => ψ c) 0, ?_⟩
    apply memℓp_gen
    refine (hf.summable_iff ?_).mp ?_
    · intro c hc
      simp [Function.extend_apply' _ _ _ hc]
    · exact ((lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).congr
        fun c => by simp only [Function.comp_apply, hf.extend_apply]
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

/-- Embed completed amplitudes isometrically by zero-extension along an injective configuration map. -/
noncomputable def completedCoordinateEmbedding
    (f : Config → Config') (hf : Function.Injective f) :
    CompletedFock Config →ₗᵢ[ℂ] CompletedFock Config' :=
  { completedCoordinateEmbeddingLinear f hf with
    norm_map' := by
      intro ψ
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp ψ]
      congr 1
      rw [← hf.tsum_eq]
      · apply tsum_congr
        intro c
        change ‖Function.extend f (fun d => ψ d) 0 (f c)‖ ^ _ = _
        rw [hf.extend_apply]
      · intro c hc
        by_contra h
        apply hc
        change ‖Function.extend f (fun d => ψ d) 0 c‖ ^ (2 : ℝ≥0∞).toReal = 0
        rw [Function.extend_apply' _ _ _ h]
        simp }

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
  ext d
  rw [completedCoordinateEmbedding_apply]
  by_cases hd : d ∈ Set.range f
  · rcases hd with ⟨q, rfl⟩
    rw [hf.extend_apply]
    simp [completedBasisState, lp.single_apply, Pi.single_apply, hf.eq_iff]
  · have hne : d ≠ f c := fun h => hd ⟨c, h.symm⟩
    rw [Function.extend_apply' _ _ _ hd]
    simp [completedBasisState_apply_of_ne hne]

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
  classical
  ext d
  simp [completedBasisState, lp.single_apply, Pi.single_apply, hf.eq_iff]

/-- Pulling back a basis state outside the image of an injective configuration map
gives zero. -/
@[simp]
theorem completedCoordinatePullback_basisState_of_not_mem
    (f : Config → Config') (hf : Function.Injective f)
    (d : Config') (hd : d ∉ Set.range f) :
    completedCoordinatePullback f hf (completedBasisState d) = 0 := by
  classical
  ext c
  rw [completedCoordinatePullback_apply]
  have hne : f c ≠ d := fun h => hd ⟨c, h⟩
  simp [completedBasisState_apply_of_ne hne]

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

/-! ## Diagonal-domain transport under masked coordinate shifts -/

section DiagonalShift

/-- A masked coordinate permutation with unit-modulus coefficients and a constant weight shift
preserves the maximal diagonal domain. -/
theorem mem_completedDiagonalDomain_of_maskedReindex
    (w : Config → ℂ) (e : Config ≃ Config) (p : Config → Prop)
    [DecidablePred p] (a : Config → ℂ) (c : ℂ)
    (A : CompletedFock Config →L[ℂ] CompletedFock Config)
    (hA : ∀ ψ n, A ψ n = if p n then a n * ψ (e n) else 0)
    (hshift : ∀ n, p n → w n = w (e n) + c)
    (ha : ∀ n, ‖a n‖ = 1) {ψ : CompletedFock Config}
    (hψ : ψ ∈ completedDiagonalDomain w) :
    A ψ ∈ completedDiagonalDomain w := by
  rw [mem_completedDiagonalDomain_iff]
  have hmem := mem_completedDiagonalDomain_add_const w c hψ
  have hout := lp.memℓp
    (completedReindex e (completedDiagonalOperator (fun n => w n + c) ⟨ψ, hmem⟩))
  exact hout.mono' fun n => by
    rw [completedReindex_apply, completedDiagonalOperator_apply, hA]
    by_cases hn : p n
    · rw [ite_eq_left hn, hshift n hn]
      simp [ha n]
    · rw [ite_eq_right hn, mul_zero, norm_zero]
      exact norm_nonneg _

/-- On an invariant diagonal domain, the commutator with a masked coordinate permutation is
its constant weight shift times the original map. The commutator is an identity of linear
maps on that domain, not a product of unrestricted unbounded operators. -/
theorem completedDiagonalOperator_commutator_of_maskedReindex
    (w : Config → ℂ) (e : Config ≃ Config) (p : Config → Prop)
    [DecidablePred p] (a : Config → ℂ) (c : ℂ)
    (A : CompletedFock Config →L[ℂ] CompletedFock Config)
    (hA : ∀ ψ n, A ψ n = if p n then a n * ψ (e n) else 0)
    (hshift : ∀ n, p n → w n = w (e n) + c)
    (hdom : ∀ ψ ∈ (completedDiagonalOperator w).domain, A ψ ∈ (completedDiagonalOperator w).domain) :
    (completedDiagonalOperator w).toFun.comp
        (A.toLinearMap.restrict (p := (completedDiagonalOperator w).domain)
          (q := (completedDiagonalOperator w).domain) hdom) -
      A.toLinearMap.comp (completedDiagonalOperator w).toFun =
      c • (A.toLinearMap.comp ((completedDiagonalOperator w).domain).subtype) := by
  apply LinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  change w n * A (ψ : CompletedFock Config) n -
    A ((completedDiagonalOperator w).toFun ψ) n =
      c * A (ψ : CompletedFock Config) n
  simp only [hA]
  by_cases hn : p n
  · simp only [ite_eq_left hn]
    rw [show (completedDiagonalOperator w).toFun ψ (e n) =
      w (e n) * (ψ : CompletedFock Config) (e n) from rfl, hshift n hn]
    ring
  · simp [hn]

end DiagonalShift

end
end Common
end SecondQuantization
