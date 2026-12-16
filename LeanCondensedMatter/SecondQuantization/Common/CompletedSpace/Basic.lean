import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option linter.style.header false

/-!
# Completed Fock space over an arbitrary configuration type

This module owns the statistics-independent Hilbert completion of an algebraic Fock space.
For an arbitrary configuration type `Config`, the completed space is the square-summable complex
amplitude space `ℓ²(Config, ℂ)`. The canonical finite-support algebraic Fock space embeds
coordinatewise with dense range.

Statistics-specific layers should specialize `Config` to their own occupation type and keep only
occupation/sign/operator semantics locally.
-/

namespace SecondQuantization
namespace Common

open scoped ENNReal

noncomputable section

/-- The completed Fock space over a configuration type: square-summable complex amplitudes. -/
abbrev CompletedFock (Config : Type*) :=
  lp (fun _ : Config => ℂ) 2

variable {Config : Type*}

/-- The canonical configuration-basis vector in completed Fock space. -/
noncomputable def completedBasisState (c : Config) : CompletedFock Config := by
  classical
  exact lp.single 2 c 1

/-- The canonical configuration Hilbert basis of completed Fock space. -/
noncomputable def completedHilbertBasis :
    HilbertBasis Config ℂ (CompletedFock Config) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (CompletedFock Config))

@[simp]
theorem completedHilbertBasis_apply (c : Config) :
    completedHilbertBasis (Config := Config) c = completedBasisState c := by
  classical
  simpa [completedHilbertBasis, completedBasisState] using
    (completedHilbertBasis (Config := Config)).repr_self c

@[simp]
theorem norm_completedBasisState (c : Config) : ‖completedBasisState c‖ = 1 := by
  rw [← completedHilbertBasis_apply]
  exact completedHilbertBasis.orthonormal.norm_eq_one c

/-- Inner product with a completed basis vector in the first slot evaluates the corresponding
coordinate. -/
@[simp]
theorem inner_completedBasisState_left (c : Config) (ψ : CompletedFock Config) :
    inner ℂ (completedBasisState c) ψ = ψ c := by
  rw [← completedHilbertBasis_apply]
  exact ((completedHilbertBasis (Config := Config)).repr_apply_apply ψ c).symm

@[simp]
theorem completedBasisState_apply_self (c : Config) :
    completedBasisState c c = 1 := by
  classical
  exact lp.single_apply_self 2 c 1

@[simp]
theorem completedBasisState_apply_of_ne {c d : Config} (h : c ≠ d) :
    completedBasisState d c = 0 := by
  classical
  exact lp.single_apply_ne 2 d 1 h

/-- The coordinate-preserving inclusion of algebraic Fock space into its `ℓ²` completion. -/
noncomputable def algebraicToCompleted :
    AlgebraicFock Config →ₗ[ℂ] CompletedFock Config where
  toFun x :=
    ⟨fun c => x c, (memℓp_zero x.hasFiniteSupport).of_exponent_ge zero_le⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem algebraicToCompleted_apply (x : AlgebraicFock Config) (c : Config) :
    algebraicToCompleted x c = x c :=
  rfl

@[simp]
theorem algebraicToCompleted_basisState (c : Config) :
    algebraicToCompleted (basisState c) = completedBasisState c := by
  classical
  exact lp.ext (Finsupp.single_eq_pi_single c (1 : ℂ))

/-- The algebraic-to-completed inclusion loses no finite-support vector. -/
theorem algebraicToCompleted_injective :
    Function.Injective
      (algebraicToCompleted : AlgebraicFock Config → CompletedFock Config) := by
  intro x y hxy
  exact Finsupp.ext fun c => congrArg (fun z : CompletedFock Config => z c) hxy

private theorem dense_span_completedHilbertBasis :
    Dense (Submodule.span ℂ (Set.range (completedHilbertBasis (Config := Config))) :
      Set (CompletedFock Config)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr completedHilbertBasis.dense_span

/-- Finite-support algebraic Fock vectors are dense in the completed `ℓ²` space. -/
theorem algebraicToCompleted_denseRange :
    DenseRange
      (algebraicToCompleted : AlgebraicFock Config → CompletedFock Config) := by
  change Dense (LinearMap.range (algebraicToCompleted (Config := Config)) : Set (CompletedFock Config))
  refine dense_span_completedHilbertBasis.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨c, rfl⟩
  exact ⟨basisState c, (algebraicToCompleted_basisState c).trans (completedHilbertBasis_apply c).symm⟩

/-- Continuous linear maps out of completed Fock space are determined by their values on the
canonical completed basis. -/
theorem continuousLinearMap_ext_completedBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : CompletedFock Config →L[ℂ] E}
    (h : ∀ c : Config, A (completedBasisState c) = B (completedBasisState c)) :
    A = B := by
  apply ContinuousLinearMap.ext_on dense_span_completedHilbertBasis
  rintro _ ⟨c, rfl⟩
  exact h c

/-- Continuous linear maps out of completed Fock space are determined by their values on the dense
finite-support algebraic core. -/
theorem continuousLinearMap_ext_algebraicCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : CompletedFock Config →L[ℂ] E}
    (h : ∀ x : AlgebraicFock Config, A (algebraicToCompleted x) = B (algebraicToCompleted x)) :
    A = B := by
  exact continuousLinearMap_ext_completedBasis fun c => by simpa using h (basisState c)

/-- Intertwining of bounded completed products with algebraic products on the dense
Fock core. The configuration set is arbitrary; no thermal or particle-statistics data is required. -/
theorem completedProduct_comp_algebraicToCompleted_of_core
    (A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (T U : CompletedFock Config →L[ℂ] CompletedFock Config)
    (hT : T.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp A)
    (hU : U.toLinearMap.comp algebraicToCompleted = algebraicToCompleted.comp B) :
    (T * U).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (A * B) := by
  change T.toLinearMap.comp (U.toLinearMap.comp algebraicToCompleted) = _
  rw [hU, ← LinearMap.comp_assoc, hT]
  rfl

end
end Common
end SecondQuantization
