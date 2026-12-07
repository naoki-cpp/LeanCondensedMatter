import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.ExternalSupportSplit

set_option linter.style.header false

/-!
# External-bearing / vacuum diagram decomposition

Every external-insertion diagram splits canonically into an external-bearing diagram containing
all externally supported interaction vertices and an ordinary quartic diagram containing the
remaining vacuum interaction vertices. This module extracts the actual diagrams from the
support-based split and records their exact reconstruction.

The external-bearing diagram may contain multiple mutually disconnected components, each
meeting at least one external insertion. Its absence of purely vacuum components is proved
in `ExternalSupportConnectivity`; this does not imply full external connectedness.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The external-bearing diagram obtained by retaining all connected components meeting the
external sector. Multiple externally supported connected components are retained. -/
noncomputable def ExternalInsertionDiagram.externalBearingDiagram
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N
      (externallySupportedInteractionPart d.vertexGraph) :=
  d.slotSplitExternal (externallySupportedInteractionPart_subset d.vertexGraph)
    d.pairing_isSplit_externallySupportedInteractionPart

/-- The canonical external-bearing restriction retains all external labels. -/
@[simp]
theorem ExternalInsertionDiagram.externalBearingDiagram_externalLabel
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (e : Fin (2 * E)) :
    d.externalBearingDiagram.externalLabel e = d.externalLabel e := rfl

/-- Embedding the external-bearing pairing into the original leg coordinates
intertwines its partner map with the ambient pairing partner. -/
theorem ExternalInsertionDiagram.externalBearingDiagram_partner
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (i : Fin (2 * (2 * (externallySupportedInteractionPart d.vertexGraph).card + E))) :
    d.pairing.partner
        (externalInsertionSlotLegSplitting (E := E)
          (externallySupportedInteractionPart_subset d.vertexGraph) (Sum.inl i)) =
      externalInsertionSlotLegSplitting (E := E)
        (externallySupportedInteractionPart_subset d.vertexGraph)
        (Sum.inl (d.externalBearingDiagram.pairing.partner i)) :=
  Combinatorics.PairingOn.partner_splitLeft
    (externalInsertionSlotLegSplitting (E := E) (externallySupportedInteractionPart_subset d.vertexGraph))
    d.pairing_isSplit_externallySupportedInteractionPart i

/-- The ordinary quartic diagram formed by the vacuum components of an external-insertion
diagram. -/
noncomputable def ExternalInsertionDiagram.vacuumDiagram
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4) (S \ (externallySupportedInteractionPart d.vertexGraph)) :=
  d.slotSplitVacuum (externallySupportedInteractionPart_subset d.vertexGraph)
    d.pairing_isSplit_externallySupportedInteractionPart

/-- The canonical external-bearing and vacuum diagrams reconstruct the original diagram. -/
theorem ExternalInsertionDiagram.externalBearing_vacuum_reconstruction
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    ExternalInsertionDiagram.ofSlotSplit
        (externallySupportedInteractionPart_subset d.vertexGraph)
        d.externalBearingDiagram d.vacuumDiagram = d :=
  d.ofSlotSplit_slotSplit (externallySupportedInteractionPart_subset d.vertexGraph)
    d.pairing_isSplit_externallySupportedInteractionPart

end Common
end SecondQuantization
