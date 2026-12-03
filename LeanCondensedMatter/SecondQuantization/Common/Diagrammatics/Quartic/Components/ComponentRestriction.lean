import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Connected

set_option linter.style.header false

/-!
# Quartic component restriction

Restriction is the general dependent-leg restriction transported back to flattened
four-leg coordinates.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- Restrict a quartic diagram using the general dependent-leg construction. -/
noncomputable def QuarticDiagram.restrictComponent {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : QuarticDiagram Label N B :=
  (quarticDiagramEquivVertexDiagram B).symm
    ((quarticDiagramEquivVertexDiagram S d).restrictComponent
      (by rwa [quarticDiagramEquivVertexDiagram_vertexGraph]))

/-- Restriction commutes with the change of leg coordinates. -/
theorem quarticDiagramEquivVertexDiagram_restrictComponent {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (hB' : B ∈ (quarticDiagramEquivVertexDiagram S d).vertexGraph.componentPartitionOn.parts) :
    quarticDiagramEquivVertexDiagram B (d.restrictComponent hB) =
      (quarticDiagramEquivVertexDiagram S d).restrictComponent hB' :=
  Equiv.apply_symm_apply _ _

/-- The restricted vertex label is its ambient label. -/
@[simp]
theorem QuarticDiagram.restrictComponent_vertexLabel_equivSigmaParts
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts) (v : ↥(B : Finset (Fin N))) :
    (d.restrictComponent B.2).vertexLabel v =
      d.vertexLabel (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm ⟨B, v⟩) :=
  rfl

/-- The connected restriction is the general connected restriction in quartic coordinates. -/
noncomputable def QuarticDiagram.restrictComponentConnected {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : ConnectedQuarticDiagram Label N B :=
  ⟨d.restrictComponent hB, by
    let D := quarticDiagramEquivVertexDiagram S d
    have hB' : B ∈ D.vertexGraph.componentPartitionOn.parts := by
      simpa only [D, quarticDiagramEquivVertexDiagram_vertexGraph] using hB
    change (d.restrictComponent hB).vertexGraph.Preconnected ∧ B.Nonempty
    rw [← quarticDiagramEquivVertexDiagram_vertexGraph (d.restrictComponent hB),
      quarticDiagramEquivVertexDiagram_restrictComponent d hB hB']
    exact D.restrictComponent_isConnected hB'⟩

end Common
end SecondQuantization
