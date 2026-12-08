import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Algebra.BigOperators.ModEq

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

private def ExternalInsertionDiagram.ambientInteractionVertex
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (v : ↥(interactionSector
      (B : Finset (ExternalInsertionVertex E S)))) : ↥S :=
  ⟨v.1, interactionSector_subset
    (B : Finset (ExternalInsertionVertex E S)) v.2⟩

private noncomputable def ExternalInsertionDiagram.componentLegPosition
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : ExternalInsertionLeg (d.externalPairCount B)
      (interactionSector (B : Finset (ExternalInsertionVertex E S)))) :
    Fin (2 * (2 * S.card + E)) :=
  d.componentDiagramLeg B
    ((externalInsertionLegEquiv (d.externalPairCount B)
      (interactionSector (B : Finset (ExternalInsertionVertex E S)))).symm p)

private theorem ExternalInsertionDiagram.componentLegPosition_external
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (e : Fin (2 * d.externalPairCount B)) :
    d.componentLegPosition B (Sum.inl e) =
      externalInsertionExternalLeg E S (d.externalSectorOrderIso B e).1 := by
  change d.componentDiagramLeg B
      (externalInsertionExternalLeg (d.externalPairCount B)
        (interactionSector (B : Finset (ExternalInsertionVertex E S))) e) = _
  exact d.componentDiagramLeg_external B e

private theorem ExternalInsertionDiagram.componentLegPosition_interaction
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (v : ↥(interactionSector
      (B : Finset (ExternalInsertionVertex E S)))) (l : Fin 4) :
    d.componentLegPosition B (Sum.inr (v, l)) =
      externalInsertionInteractionLeg (E := E) (d.ambientInteractionVertex B v) l := by
  change d.componentDiagramLeg B
      (externalInsertionInteractionLeg (E := d.externalPairCount B) v l) = _
  exact d.componentDiagramLeg_interaction B v l

private theorem ExternalInsertionDiagram.componentInteractionLeg_lt_iff
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B C : d.vertexGraph.componentPartition.parts) (hBC : B ≠ C)
    (v : ↥(interactionSector
      (B : Finset (ExternalInsertionVertex E S)))) (l : Fin 4)
    (w : ↥(interactionSector
      (C : Finset (ExternalInsertionVertex E S)))) (k : Fin 4) :
    d.componentLegPosition C (Sum.inr (w, k)) <
        d.componentLegPosition B (Sum.inr (v, l)) ↔
      d.ambientInteractionVertex C w < d.ambientInteractionVertex B v := by
  rw [d.componentLegPosition_interaction, d.componentLegPosition_interaction]
  have hvw :
      d.ambientInteractionVertex B v ≠ d.ambientInteractionVertex C w := by
    intro hvw
    apply hBC
    apply interactionSector_component_unique d.vertexGraph
      (d.ambientInteractionVertex B v) B C
    · exact v.2
    · have hvwVal : (v.1 : Fin N) = w.1 :=
        congrArg Subtype.val hvw
      change (v.1 : Fin N) ∈
        interactionSector (C : Finset (ExternalInsertionVertex E S))
      rw [hvwVal]
      exact w.2
  rw [externalInsertionInteractionLeg_lt_iff]
  simp [hvw.symm]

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
  have heven : 2 ∣ Fintype.card (Fin 4) := by decide
  refine FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(interactionSector B.1)) (L := fun _ _ => Fin 4)
    (κ := ↥S) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => heven) (fun B v => d.ambientInteractionVertex B v) ?_ ?_ ?_
  · intro B C _ p q
    change d.componentLegPosition C (.inl q) < d.componentLegPosition B (.inl p) ↔ _
    simp only [d.componentLegPosition_external, d.componentExternalShuffle_slotEquiv_apply,
      Fin.lt_def, externalInsertionExternalLeg_val]
  · intro B C p v q
    change d.componentLegPosition B (.inl p) < d.componentLegPosition C (.inr (v, q))
    rw [d.componentLegPosition_external, d.componentLegPosition_interaction]
    exact externalInsertionExternalLeg_lt_interactionLeg
      (d.externalSectorOrderIso B p).1 (d.ambientInteractionVertex C v) q
  · intro B C hBC v w p q
    exact d.componentInteractionLeg_lt_iff B C hBC v p w q


end Common
end SecondQuantization
