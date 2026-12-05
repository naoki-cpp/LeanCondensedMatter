module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Spectrum

public section

set_option linter.style.header false

/-!
# Compact operators

Compactness of rank-one continuous linear maps and preservation of compactness under
continuous functional calculus for functions vanishing at zero.
-/

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace InnerProductSpace

/-- Rank-one continuous linear maps are compact. -/
theorem isCompactOperator_rankOne (x : E) (y : F) :
    IsCompactOperator (rankOne 𝕜 x y : F →L[𝕜] E) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 x)

end InnerProductSpace

section FunctionalCalculus

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Filter Topology
open scoped NonUnitalContinuousFunctionalCalculus ContinuousMapZero

/-- If `T` is a compact self-adjoint operator and a continuous real function vanishes at zero,
then its continuous functional calculus is compact. The non-unital CFC induction principle
reduces the proof to algebraic closure and norm-closedness of the compact operators. -/
theorem isCompactOperator_cfc_of_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hcompact : IsCompactOperator T) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    IsCompactOperator (cfc f T : H →L[ℂ] H) := by
  let φ : C(quasispectrum ℝ T, ℝ)₀ →⋆ₙₐ[ℝ] (H →L[ℂ] H) := cfcₙHom hT
  have hid : φ (.id (quasispectrum ℝ T)) = T := cfcₙHom_id hT
  have hcont : Continuous φ := cfcₙHom_continuous hT
  have hclosed : IsClosed {x : H →L[ℂ] H | IsCompactOperator x} :=
    isClosed_setOfPred_isCompactOperator
  have h (g : C(quasispectrum ℝ T, ℝ)₀) : IsCompactOperator (φ g : H →L[ℂ] H) := by
    induction g using ContinuousMapZero.induction_on_of_compact with
    | zero => rw [map_zero]; exact isCompactOperator_zero
    | id => rwa [hid]
    | star_id => rwa [map_star, hid, hT.star_eq]
    | add g k hg hk => rw [map_add]; exact hg.add hk
    | mul g k hg hk => rw [map_mul]; exact hg.comp_clm (φ k)
    | smul r g hg => rw [map_smul]; exact hg.smul r
    | frequently g hg => exact hclosed.mem_of_frequently_of_tendsto hg (hcont.tendsto g)
  rw [← cfcₙ_eq_cfc hf.continuousOn hf0, cfcₙ_apply f T hf.continuousOn hf0 hT]
  exact h _

end FunctionalCalculus
