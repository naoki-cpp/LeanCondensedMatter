import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.TwoPoint.Core.OneParticleIrreducible
import Mathlib.Combinatorics.SimpleGraph.Operations

set_option linter.style.header false

/-!
# Connected components after cutting a two-point propagator

Removing one paired propagator preserves all the other propagators, including lines parallel to
the removed one. Every surviving paired line therefore lies entirely in a connected component of
the cut graph. When the cut separates the two external vertices, their cut-graph component blocks
are different and no surviving line can join these blocks.

Use the existing `SimpleGraph.componentBlock` API rather than a parallel diagram-specific
component type. These statements concern the combinatorics of a single cut; splitting the paired
diagram into properly relabelled 1PI blocks is a separate construction.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Recover the original vertex graph by restoring the edge of the cut pair. -/
theorem TwoPointDiagram.vertexGraph_eq_withoutPropagator_sup_edge
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (cut : Fin (2 * (2 * S.card + 1))) :
    d.vertexGraph =
      d.vertexGraphWithoutPropagator cut ⊔
        SimpleGraph.edge (twoPointVertexOfLeg cut)
          (twoPointVertexOfLeg (d.pairing.partner cut)) :=
  d.pairing.vertexGraph_eq_withoutPair_sup_edge twoPointVertexOfLeg cut

/-- If cutting one propagator separates the external vertices of a connected diagram, then
its two endpoints also become disconnected. In particular, no parallel propagator survives
between those endpoints. -/
theorem TwoPointDiagram.separatingCut_endpoints_not_reachable
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (twoPointVertexOfLeg cut) (twoPointVertexOfLeg (d.pairing.partner cut)) := by
  intro hab
  have hfull : d.vertexGraph.Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) := hconnected.2
  rw [d.vertexGraph_eq_withoutPropagator_sup_edge cut] at hfull
  exact hsep (SimpleGraph.reachable_sup_edge_of_reachable _ _ _ hab hfull)

/-- Every external-separating internal line is a bridge in the original vertex graph.
The conclusion is expressed by Mathlib's canonical `SimpleGraph.IsBridge` predicate. -/
theorem TwoPointDiagram.isBridge_of_separatingCut
    (d : TwoPointDiagram ExternalLabel InternalLabel N S)
    (hconnected : d.IsExternallyConnected)
    (cut : Fin (2 * (2 * S.card + 1)))
    (hsep : ¬ (d.vertexGraphWithoutPropagator cut).Reachable
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) :
    d.vertexGraph.IsBridge
      s(twoPointVertexOfLeg cut, twoPointVertexOfLeg (d.pairing.partner cut)) := by
  rw [d.vertexGraph_eq_withoutPropagator_sup_edge cut, SimpleGraph.isBridge_sup_edge]
  exact SimpleGraph.IsBridge.of_not_reachable
    (d.separatingCut_endpoints_not_reachable hconnected cut hsep)

end Common
end SecondQuantization
