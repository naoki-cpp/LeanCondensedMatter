import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option linter.style.header false

/-!
# Double adjoints of unbounded operators

A closed, densely defined operator between real or complex Hilbert spaces has densely defined
adjoint and agrees with its double adjoint. The argument uses orthogonal complements
of operator graphs and does not depend on a particular quantum-mechanical realization.
-/

open Set WithLp

noncomputable section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A closed linear subspace of the product Hilbert space equals its double graph-adjoint. -/
private theorem Submodule.adjoint_adjoint_eq_of_isClosed
    (g : Submodule 𝕜 (E × F)) (hg : IsClosed (g : Set (E × F))) :
    g.adjoint.adjoint = g := by
  let gw : Submodule 𝕜 (WithLp 2 (E × F)) :=
    g.comap (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap
  ext z
  constructor
  · intro hz
    have hclosed : IsClosed (gw : Set (WithLp 2 (E × F))) :=
      hg.preimage (WithLp.prod_continuous_ofLp 2 E F)
    change toLp 2 z ∈ gw
    rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.mem_orthogonal]
    intro w hw
    have hrot : ((ofLp w).2, -(ofLp w).1) ∈ g.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro a b hab
      have h := (gw.mem_orthogonal w).mp hw (toLp 2 (a, b)) hab
      simpa only [prod_inner_apply, ofLp_toLp, inner_neg_right, sub_eq_add_neg, neg_neg,
        add_comm] using h
    have h := (g.adjoint.mem_adjoint_iff z).mp hz _ _ hrot
    simpa only [prod_inner_apply, ofLp_toLp, inner_neg_left, sub_eq_add_neg, neg_add_rev,
      neg_neg, neg_zero, add_comm] using congrArg Neg.neg h
  · intro hz
    rw [Submodule.mem_adjoint_iff]
    intro u v huv
    have h := (g.mem_adjoint_iff _).mp huv z.1 z.2 hz
    rw [sub_eq_zero] at h ⊢
    simpa only [inner_conj_symm] using congrArg (starRingEnd 𝕜) h.symm

namespace LinearPMap

variable (A : E →ₗ.[𝕜] F)

/-- The adjoint of a densely defined closed operator is densely defined. -/
theorem adjoint_denseDomain_of_isClosed
    (hDense : Dense (A.domain : Set E)) (hClosed : A.IsClosed) :
    Dense (A.adjoint.domain : Set F) := by
  have hgraph : A.graph.adjoint.adjoint = A.graph :=
    Submodule.adjoint_adjoint_eq_of_isClosed A.graph hClosed
  have hbot : (A.adjoint.domain : Submodule 𝕜 F)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hy0 : (0, y) ∈ A.graph.adjoint.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro u v huv
      have hmem : (u, v) ∈ A.adjoint.graph := by
        simpa only [A.adjoint_graph_eq_graph_adjoint hDense] using huv
      have horth : inner 𝕜 u y = 0 :=
        (A.adjoint.domain.mem_orthogonal y).1 hy u (LinearPMap.mem_domain_of_mem_graph hmem)
      simpa using horth
    rw [hgraph] at hy0
    exact A.graph_fst_eq_zero_snd hy0 rfl
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  rw [(Submodule.topologicalClosure_eq_top_iff).2 hbot]
  rfl

/-- A densely defined closed operator equals its double adjoint. -/
theorem adjoint_adjoint_eq_of_isClosed
    (hDense : Dense (A.domain : Set E)) (hClosed : A.IsClosed) :
    A.adjoint.adjoint = A := by
  have hAdjDense := A.adjoint_denseDomain_of_isClosed hDense hClosed
  apply LinearPMap.eq_of_eq_graph
  rw [A.adjoint.adjoint_graph_eq_graph_adjoint hAdjDense,
    A.adjoint_graph_eq_graph_adjoint hDense, Submodule.adjoint_adjoint_eq_of_isClosed _ hClosed]

end LinearPMap

/-! ## Generic self-adjointness criterion -/

namespace LinearPMap

noncomputable section

open Set
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {A : H →ₗ.[𝕜] H}

/-- For a densely defined symmetric partial operator, self-adjointness is equivalent to the reverse
adjoint-domain inclusion. The forward inclusion is already supplied by symmetry. -/
theorem isSelfAdjoint_iff_adjoint_domain_le_of_isFormalAdjoint
    (hdense : Dense ((A.domain : Submodule 𝕜 H) : Set H))
    (hsymm : A.IsFormalAdjoint A) :
    IsSelfAdjoint A ↔ A.adjoint.domain ≤ A.domain := by
  constructor
  · intro hself
    have hadj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hself
    rw [hadj]
  · intro hdom
    rw [LinearPMap.isSelfAdjoint_def]
    have hle : A ≤ A.adjoint := hsymm.le_adjoint hdense
    have hdomain : A.domain = A.adjoint.domain := le_antisymm hle.1 hdom
    exact (LinearPMap.eq_of_le_of_domain_eq hle hdomain).symm

end

end LinearPMap
