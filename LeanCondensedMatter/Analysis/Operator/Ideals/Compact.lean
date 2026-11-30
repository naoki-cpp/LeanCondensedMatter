module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.RCLike.Lemmas

public section

set_option linter.style.header false

/-!
# Compact operators

Rank-one maps are compact, and a uniformly separated family in the image of a bounded
family under a compact operator has finite index type.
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

namespace IsCompactOperator

variable {𝕜' E' F' ι : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜' F']

/-- A bounded indexed family with uniformly separated images under a compact operator
has finite index type. -/
theorem finite_index_of_pairwise_le_dist {A : E' →L[𝕜'] F'} (hA : IsCompactOperator A)
    (e : ι → E') {r ε : ℝ} (he : ∀ i, ‖e i‖ ≤ r) (hε : 0 < ε)
    (hsep : Pairwise fun i j => ε ≤ dist (A (e i)) (A (e j))) : Finite ι := by
  obtain ⟨K, hK, hKsub⟩ := hA.image_closedBall_subset_compact r
  let g : ι → F' := fun i => A (e i)
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  have hclosed : Topology.IsClosedEmbedding g :=
    Metric.isClosedEmbedding_of_pairwise_le_dist hε hsep
  have hpre : g ⁻¹' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact hKsub ⟨e i, by simpa using he i, rfl⟩
  have hc := hclosed.isCompact_preimage hK
  rw [hpre] at hc
  exact Finite.of_finite_univ hc.finite_of_discrete

end IsCompactOperator
