import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SlotLegSplitting

set_option linter.style.header false

/-!
# Canonical external-support slot split

For an arbitrary external-insertion diagram, the interaction slots belonging to components that meet
the external sector form a canonical finite subset. All remaining interaction slots lie in pure
vacuum components.

The pairing cannot cross between these two sectors. This supplies the semantic split used later to
decompose a fixed-external diagram into a vacuum-free external-bearing piece and a quartic vacuum
piece.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The canonical divide between externally supported interaction slots and the remaining vacuum
slots is respected by the ambient pairing. -/
theorem ExternalInsertionDiagram.pairing_isSplit_externallySupportedInteractionPart
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.pairing.IsSplit
      (externalInsertionSlotLegSplitting (E := E)
        (externallySupportedInteractionPart_subset d.vertexGraph)) := by
  classical
  let T := (externallySupportedInteractionPart d.vertexGraph)
  let hT : T ⊆ S := (externallySupportedInteractionPart_subset d.vertexGraph)
  let split := externalInsertionSlotLegSplitting (E := E) hT
  have hleft (leg : Fin (2 * (2 * S.card + E))) :
      (∃ i : Fin (2 * (2 * T.card + E)), split (Sum.inl i) = leg) ↔
        ComponentMeetsExternal
          (d.vertexGraph.componentBlock (externalInsertionVertexOfLeg leg)) := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E T).symm.surjective i
      dsimp only [split]
      rcases x with e | ⟨v, l⟩
      · rw [externalInsertionSlotLegSplitting_external]
        change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionExternalLeg E S e)))
        simpa using
          (show ComponentMeetsExternal (d.vertexGraph.componentBlock (Sum.inl e)) from
            ⟨e, d.vertexGraph.self_mem_componentBlock (Sum.inl e)⟩)
      · rw [externalInsertionSlotLegSplitting_left_interaction]
        let vS : ↥S := ⟨v.1, hT v.2⟩
        change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionInteractionLeg (E := E) vS l)))
        simpa using (mem_externallySupportedInteractionPart d.vertexGraph vS).1 v.2
    · obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E S).symm.surjective leg
      intro hmeet
      rcases x with e | ⟨v, l⟩
      · exact ⟨(externalInsertionLegEquiv E T).symm (Sum.inl e),
          externalInsertionSlotLegSplitting_external hT e⟩
      · change ComponentMeetsExternal
          (d.vertexGraph.componentBlock
            (externalInsertionVertexOfLeg (externalInsertionInteractionLeg (E := E) v l))) at hmeet
        rw [externalInsertionVertexOfLeg_interactionLeg] at hmeet
        have hvT : v.1 ∈ T := (mem_externallySupportedInteractionPart d.vertexGraph v).2 hmeet
        exact ⟨(externalInsertionLegEquiv E T).symm (Sum.inr (⟨v.1, hvT⟩, l)),
          externalInsertionSlotLegSplitting_left_interaction hT ⟨v.1, hvT⟩ l⟩
  intro i
  let leg := split (Sum.inl i)
  have hmeet := (hleft leg).1 ⟨i, rfl⟩
  have hblock :
      d.vertexGraph.componentBlock (externalInsertionVertexOfLeg leg) =
        d.vertexGraph.componentBlock (externalInsertionVertexOfLeg (d.pairing.partner leg)) :=
    d.pairing.vertexGraph_componentBlock_partner (externalInsertionVertexOfLeg (E := E)) leg
  have hpartner : ComponentMeetsExternal
      (d.vertexGraph.componentBlock (externalInsertionVertexOfLeg (d.pairing.partner leg))) := by
    rw [← hblock]
    exact hmeet
  obtain ⟨j, hj⟩ := (hleft (d.pairing.partner leg)).2 hpartner
  exact ⟨j, hj.symm⟩

end Common
end SecondQuantization
