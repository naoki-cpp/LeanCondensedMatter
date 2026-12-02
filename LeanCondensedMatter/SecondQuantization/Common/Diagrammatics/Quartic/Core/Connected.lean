import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Diagram
import LeanCondensedMatter.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Connectivity of labelled quartic diagrams

The vertex graph and connectedness predicate depend only on the pairing of four-legged vertices,
not on the vertex-label type or particle statistics.
-/

namespace SecondQuantization
namespace Common

variable {Label : Type*} {N : ℕ}

/-- The graph connecting distinct vertices whose legs are paired. -/
noncomputable def QuarticDiagram.vertexGraph {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) : SimpleGraph (↥S) :=
  d.pairing.vertexGraph vertexOfLeg

/-- A quartic diagram is connected when its vertex graph is preconnected and `S` is nonempty. -/
def QuarticDiagram.IsConnected {S : Finset (Fin N)} (d : QuarticDiagram Label N S) : Prop :=
  d.vertexGraph.Preconnected ∧ S.Nonempty

/-- The subtype of connected labelled quartic diagrams on vertex set `S`. -/
def ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) : Type _ :=
  {d : QuarticDiagram Label N S // d.IsConnected}

/-- Connected labelled quartic diagrams form a finite type when their labels do. -/
noncomputable instance ConnectedQuarticDiagram.instFintype [Fintype Label]
    {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite {d : QuarticDiagram Label N S // d.IsConnected}

/-- The constant four-leg family identifies the existing flattened diagram with
a dependent-leg vertex diagram. -/
noncomputable def quarticDiagramEquivVertexDiagram (S : Finset (Fin N)) :
    QuarticDiagram Label N S ≃ Combinatorics.VertexDiagram (fun _ : Label => Fin 4) S := by
  let e : (Σ _ : ↥S, Fin 4) ≃ Fin (2 * (2 * S.card)) :=
    (Equiv.sigmaEquivProd ↥S (Fin 4)).trans (quarticLegEquiv S).symm
  exact {
    toFun := fun d => ⟨d.vertexLabel, d.pairing.transport e⟩
    invFun := fun d => ⟨d.vertexLabel, d.pairing.transport e.symm⟩
    left_inv := by
      rintro ⟨q, p⟩
      simp
    right_inv := by
      rintro ⟨q, p⟩
      simp }

/-- The equivalence preserves the vertex incidence graph, not merely the
number of legs. -/
noncomputable def quarticDiagramEquivVertexDiagram_graphIso
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) :
    d.vertexGraph ≃g (quarticDiagramEquivVertexDiagram S d).vertexGraph := by
  let e : Fin (2 * (2 * S.card)) ≃ (Σ _ : ↥S, Fin 4) :=
    (quarticLegEquiv S).trans (Equiv.sigmaEquivProd ↥S (Fin 4)).symm
  exact Combinatorics.PairingOn.vertexGraphTransportIso d.pairing e
    vertexOfLeg Sigma.fst (Equiv.refl _) (fun _ => rfl)

/-- Both leg coordinates induce the same graph on the same vertex type. -/
theorem quarticDiagramEquivVertexDiagram_vertexGraph {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) :
    (quarticDiagramEquivVertexDiagram S d).vertexGraph = d.vertexGraph := by
  ext u v
  exact (quarticDiagramEquivVertexDiagram_graphIso d).map_rel_iff'

/-- The constant four-leg equivalence restricts to connected diagrams. -/
noncomputable def connectedQuarticDiagramEquivVertexDiagram (S : Finset (Fin N)) :
    ConnectedQuarticDiagram Label N S ≃
      {d : Combinatorics.VertexDiagram (fun _ : Label => Fin 4) S // d.IsConnected} :=
  (quarticDiagramEquivVertexDiagram S).subtypeEquiv (fun d => by
    change (d.vertexGraph.Preconnected ∧ S.Nonempty) ↔
      ((quarticDiagramEquivVertexDiagram S d).vertexGraph.Preconnected ∧ S.Nonempty)
    rw [quarticDiagramEquivVertexDiagram_vertexGraph])

end Common
end SecondQuantization
