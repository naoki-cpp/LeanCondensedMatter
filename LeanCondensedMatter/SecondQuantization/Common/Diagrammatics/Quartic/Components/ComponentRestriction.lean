import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Connected

set_option linter.style.header false

/-!
# Quartic component restriction

Restriction is the general dependent-leg restriction transported back to flattened
four-leg coordinates. The ordered quartic evaluation uses the induced inclusion
of component legs into the ambient diagram.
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

/-- Embed the flattened legs of a component into the ambient flattened legs. -/
noncomputable def QuarticDiagram.componentDiagramLeg {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (B : d.vertexGraph.componentPartitionOn.parts) :
    Fin (2 * (2 * (B : Finset (Fin N)).card)) → Fin (2 * (2 * S.card)) :=
  fun p => legOfVertexLocal
    (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm ⟨B, vertexOfLeg p⟩)
    (localLegOfLeg p)

/-- Inclusion preserves the incident vertex. -/
theorem QuarticDiagram.vertexOfLeg_componentDiagramLeg_val
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    (vertexOfLeg (d.componentDiagramLeg B p) : Fin N) = (vertexOfLeg p : Fin N) := by
  simp [componentDiagramLeg, Finpartition.equivSigmaParts]

/-- Inclusion preserves the local leg index. -/
theorem QuarticDiagram.localLegOfLeg_componentDiagramLeg
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    localLegOfLeg (d.componentDiagramLeg B p) = localLegOfLeg p := by
  simp [componentDiagramLeg]

/-- The ambient and restricted partner maps intertwine under leg inclusion. -/
theorem QuarticDiagram.componentDiagramLeg_restrictComponent_partner
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts)
    (p : Fin (2 * (2 * (B : Finset (Fin N)).card))) :
    d.componentDiagramLeg B ((d.restrictComponent B.2).pairing.partner p) =
      d.pairing.partner (d.componentDiagramLeg B p) := by
  let D := quarticDiagramEquivVertexDiagram S d
  have hB : (B : Finset (Fin N)) ∈ D.vertexGraph.componentPartitionOn.parts := by
    simpa only [D, quarticDiagramEquivVertexDiagram_vertexGraph] using B.2
  let eS : (Σ _ : ↥S, Fin 4) ≃ Fin (2 * (2 * S.card)) :=
    (Equiv.sigmaEquivProd ↥S (Fin 4)).trans (quarticLegEquiv S).symm
  let eB : (Σ _ : ↥(B : Finset (Fin N)), Fin 4) ≃ Fin (2 * (2 * (B : Finset (Fin N)).card)) :=
    (Equiv.sigmaEquivProd ↥(B : Finset (Fin N)) (Fin 4)).trans (quarticLegEquiv _).symm
  have hp := congrArg eS (D.restrictComponent_partner hB (eB.symm p))
  change eS ((d.pairing.transport eS).partner
    (D.includeLeg (D.vertexGraph.componentPartitionOn.le hB) (eB.symm p))) =
    eS (D.includeLeg (D.vertexGraph.componentPartitionOn.le hB)
      ((D.restrictComponent hB).pairing.partner (eB.symm p))) at hp
  simp only [PairingOn.transport_partner, Equiv.apply_symm_apply] at hp
  have hcoord (q : Σ _ : ↥(B : Finset (Fin N)), Fin 4) :
      eS (D.includeLeg (D.vertexGraph.componentPartitionOn.le hB) q) =
        d.componentDiagramLeg B (eB q) := by
    obtain ⟨v, j⟩ := q
    change legOfVertexLocal ⟨v.1, D.vertexGraph.componentPartitionOn.le hB v.2⟩ j =
      legOfVertexLocal
        (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm
          ⟨B, vertexOfLeg (legOfVertexLocal v j)⟩)
        (localLegOfLeg (legOfVertexLocal v j))
    simp only [vertexOfLeg_legOfVertexLocal, localLegOfLeg_legOfVertexLocal]
    apply congrArg (fun u : ↥S => legOfVertexLocal u j)
    apply Subtype.ext
    rfl
  rw [hcoord, hcoord, Equiv.apply_symm_apply] at hp
  exact hp.symm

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
