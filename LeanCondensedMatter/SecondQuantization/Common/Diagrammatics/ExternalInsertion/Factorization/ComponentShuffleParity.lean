import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions

set_option linter.style.header false

/-!
# External-sector parity of component leg shuffles

The canonical flattened leg order places all external insertions before all quartic interaction
legs. Each interaction vertex contributes a consecutive block of four legs. Consequently the
inter-component inversion parity of the full component-leg shuffle is determined entirely by the
one-legged external sectors.

This file keeps that reduction statistics-independent. Fermionic time-order signs consume the
result downstream.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The total ordered inter-component inversion parity of the full component-leg shuffle is exactly
the parity of the external-only component shuffle. -/
theorem ExternalInsertionDiagram.componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.componentLegShuffle.orderedBlockInversionCount blockOrder % 2 =
      d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 := by
  classical
  let e (B : d.vertexGraph.componentPartition.parts) :
      (Fin (2 * d.externalPairCount B) ⊕ (Σ _ : ↥(interactionSector B.1), Fin 4)) ≃
        Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B)) :=
    (Equiv.sumCongr (Equiv.refl (Fin (2 * d.externalPairCount B)))
      (Equiv.sigmaEquivProd (↥(interactionSector B.1)) (Fin 4))).trans
      (externalInsertionLegEquiv (d.externalPairCount B) (interactionSector B.1)).symm
  refine FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(interactionSector B.1)) (L := fun _ _ => Fin 4)
    (κ := Fin N) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => by decide) (fun _ v => v.1) ?_ ?_ ?_
  · intro B C _ p q
    change d.componentDiagramLeg C (externalInsertionExternalLeg _ _ q) <
      d.componentDiagramLeg B (externalInsertionExternalLeg _ _ p) ↔ _
    simp only [d.componentDiagramLeg_external, d.componentExternalShuffle_slotEquiv_apply,
      Fin.lt_def, externalInsertionExternalLeg_val]
  · intro B C p v q
    change d.componentDiagramLeg B (externalInsertionExternalLeg _ _ p) <
      d.componentDiagramLeg C (externalInsertionInteractionLeg v q)
    rw [d.componentDiagramLeg_external, d.componentDiagramLeg_interaction]
    exact externalInsertionExternalLeg_lt_interactionLeg _ _ _
  · intro B C hBC v w p q
    change d.componentDiagramLeg C (externalInsertionInteractionLeg w q) <
      d.componentDiagramLeg B (externalInsertionInteractionLeg v p) ↔ _
    rw [d.componentDiagramLeg_interaction, d.componentDiagramLeg_interaction,
      externalInsertionInteractionLeg_lt_iff]
    -- Distinct components cannot share an ambient vertex, so the local leg tie-break drops out.
    have hne : w.1 ≠ v.1 := by
      intro h
      exact hBC (interactionSector_component_unique d.vertexGraph
        ⟨v.1, interactionSector_subset B.1 v.2⟩ B C v.2 (h ▸ w.2))
    simp only [Subtype.mk.injEq, hne, false_and, or_false]
    rfl

end Common
end SecondQuantization
