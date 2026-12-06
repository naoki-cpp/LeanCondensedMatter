import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.OneParticleIrreducible
import Mathlib.Combinatorics.SimpleGraph.Operations

set_option linter.style.header false

/-!
# Connected components and external sides after cutting a propagator

Removing one paired propagator preserves all the other propagators, including lines parallel to
the removed one. Every surviving paired line therefore lies entirely in a connected component of
the cut graph. When the cut separates the two external vertices, their cut-graph component blocks
are different and no surviving line can join these blocks.

For an externally separating cut of a connected diagram, every vertex belongs to one of the two
canonical external sides and the removed propagator joins opposite sides. These statements concern
a single cut, not the reconstruction of relabelled 1PI blocks.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Recover the original vertex graph by restoring the edge of the cut pair. -/
theorem ExternalInsertionDiagram.vertexGraph_eq_withoutPropagator_sup_edge
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (cut : Fin (2 * (2 * S.card + 1))) :
    d.vertexGraph =
      d.vertexGraphWithoutPropagator cut ⊔
        SimpleGraph.edge ((externalInsertionVertexOfLeg (E := 1)) cut)
          ((externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut)) :=
  d.pairing.vertexGraph_eq_withoutPair_sup_edge (externalInsertionVertexOfLeg (E := 1)) cut

/-- If cutting one propagator separates the external vertices of a connected diagram, then
its two endpoints also become disconnected. In particular, no parallel propagator survives
between those endpoints. -/
theorem ExternalInsertionDiagram.separatingCut_endpoints_not_reachable
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      ((externalInsertionVertexOfLeg (E := 1)) cut) ((externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut)) := by
  intro hab
  have hfull : d.vertexGraph.Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) := hconnected _ _
  rw [d.vertexGraph_eq_withoutPropagator_sup_edge cut] at hfull
  exact hsep (SimpleGraph.reachable_sup_edge_of_reachable _ _ _ hab hfull)

/-- Every external-separating internal line is a bridge in the original vertex graph.
The conclusion is expressed by Mathlib's canonical `SimpleGraph.IsBridge` predicate. -/
theorem ExternalInsertionDiagram.isBridge_of_separatingCut
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    d.vertexGraph.IsBridge
      s((externalInsertionVertexOfLeg (E := 1)) cut, (externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut)) := by
  rw [d.vertexGraph_eq_withoutPropagator_sup_edge cut, SimpleGraph.isBridge_sup_edge]
  exact SimpleGraph.IsBridge.of_not_reachable
    (d.separatingCut_endpoints_not_reachable hconnected cut hsep)

/-- Every vertex of an externally connected two-point diagram belongs to one of
the two external connected components after a separating propagator is cut.

Together with the separation hypothesis, this proves that the cut graph has
exactly two components. The result includes the interaction vertices, so it
rules out a third disconnected component becoming isolated by this cut. -/
theorem ExternalInsertionDiagram.reachable_external_side_withoutPropagator
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)))
    (v : ExternalInsertionVertex 1 S) :
    (d.vertexGraphWithoutPropagator cut).Reachable (Sum.inl (0 : Fin 2)) v ∨
      (d.vertexGraphWithoutPropagator cut).Reachable (Sum.inl (1 : Fin 2)) v := by
  apply SimpleGraph.reachable_side_of_sup_edge_preconnected _
    ((externalInsertionVertexOfLeg (E := 1)) cut) ((externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut)) _ _ ?_ hsep v
  rw [← d.vertexGraph_eq_withoutPropagator_sup_edge cut]
  exact hconnected

/-- The removed propagator joins the two *different* canonical external sides of
the cut, in one of its two orientations. No choice of representative leg is made
by the conclusion. -/
theorem ExternalInsertionDiagram.separatingCut_endpoints_opposite_sides
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    ((d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (0 : Fin 2)) ((externalInsertionVertexOfLeg (E := 1)) cut) ∧
      (d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (1 : Fin 2)) ((externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut))) ∨
    ((d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (0 : Fin 2)) ((externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner cut)) ∧
      (d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (1 : Fin 2)) ((externalInsertionVertexOfLeg (E := 1)) cut)) := by
  apply SimpleGraph.endpoints_opposite_sides_of_sup_edge_preconnected _ _ _ _ _ ?_ hsep
  rw [← d.vertexGraph_eq_withoutPropagator_sup_edge cut]
  exact hconnected

end Common
end SecondQuantization
