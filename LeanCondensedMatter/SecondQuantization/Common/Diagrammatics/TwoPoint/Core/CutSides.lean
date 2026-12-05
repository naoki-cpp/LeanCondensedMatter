import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.CutComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.External.ExternalConnectivity

set_option linter.style.header false

/-!
# The two sides of a separating propagator

A connected two-point diagram has exactly two cut-graph components after an
external-separating propagator is removed. They are canonically distinguished by
the external vertices, without selecting an external walk or orienting the cut line.

The graph-theoretic ingredient is that if adjoining one edge makes a graph
preconnected, then every vertex is reachable from at least one endpoint of that edge.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Every vertex of an externally connected two-point diagram belongs to one of
the two external connected components after a separating propagator is cut.

Together with the separation hypothesis, this proves that the cut graph has
exactly two components. The result includes the interaction vertices, so it
rules out a third disconnected component becoming isolated by this cut. -/
theorem TwoPointDiagram.reachable_external_side_withoutPropagator
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (v : TwoPointVertex S) :
    (d.vertexGraphWithoutPropagator cut).Reachable (Sum.inl (0 : Fin 2)) v ∨
      (d.vertexGraphWithoutPropagator cut).Reachable (Sum.inl (1 : Fin 2)) v := by
  apply SimpleGraph.reachable_side_of_sup_edge_preconnected _
    (twoPointVertexOfLeg cut) (twoPointVertexOfLeg (d.pairing.partner cut)) _ _ ?_ hsep v
  rw [← d.vertexGraph_eq_withoutPropagator_sup_edge cut]
  exact (d.preconnected_iff_isExternallyConnected).2 hconnected

/-- The removed propagator joins the two *different* canonical external sides of
the cut, in one of its two orientations. No choice of representative leg is made
by the conclusion. -/
theorem TwoPointDiagram.separatingCut_endpoints_opposite_sides
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    ((d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (0 : Fin 2)) (twoPointVertexOfLeg cut) ∧
      (d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (1 : Fin 2)) (twoPointVertexOfLeg (d.pairing.partner cut))) ∨
    ((d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (0 : Fin 2)) (twoPointVertexOfLeg (d.pairing.partner cut)) ∧
      (d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (1 : Fin 2)) (twoPointVertexOfLeg cut)) := by
  apply SimpleGraph.endpoints_opposite_sides_of_sup_edge_preconnected _ _ _ _ _ ?_ hsep
  rw [← d.vertexGraph_eq_withoutPropagator_sup_edge cut]
  exact (d.preconnected_iff_isExternallyConnected).2 hconnected

end Common
end SecondQuantization
