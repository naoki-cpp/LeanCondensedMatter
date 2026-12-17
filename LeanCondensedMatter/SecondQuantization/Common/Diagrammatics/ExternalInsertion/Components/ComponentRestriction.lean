import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Restricting components of external-insertion diagrams

This module extracts the external and interaction sectors belonging to one connected component and
restricts the ambient pairing to its legs. The generic restriction is again an
`ExternalInsertionDiagram` on the component-local external and interaction sectors, including
components with no external insertions. The canonical vacuum-complement quartic diagram is
constructed separately by the external-support slot split.

The construction is statistics-independent. Partner-invariant pairing restriction is owned by
`Combinatorics.PerfectPairing.Restriction`, while external/vacuum component predicates are owned by
the shared external-component layer. This module supplies the increasing leg reindexing and the canonical component shuffle.
The induced simple graph is used only for connectivity; restriction keeps the actual paired
legs, including parallel lines and pairs incident to the same vertex.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

section

variable {External Vertex Local : Type}

/-- The right summand of a component, indexed by its ambient interaction slots. -/
private def componentInteractionEquiv {S : Finset Vertex} (B : Finset (External ⊕ ↥S)) :
    {v : ↥S // (Sum.inr v : External ⊕ ↥S) ∈ B} ≃ ↥(interactionSector B) :=
  (Equiv.subtypeEquivRight fun v : ↥S => (mem_interactionSector_subtype B v).symm).trans
    (Equiv.subtypeSubtypeEquivSubtype fun hv => interactionSector_subset B hv)

/-- Restrict any enumeration of singleton and local legs to a sector of
vertices. The local coordinate survives unchanged. -/
private def componentLegDataEquiv {I : Type} {S : Finset Vertex}
    (legs : I ≃ External ⊕ (↥S × Local)) (B : Finset (External ⊕ ↥S)) :
    {i // Sum.map id Prod.fst (legs i) ∈ B} ≃
      ↥(Finset.toLeft B) ⊕ (↥(interactionSector B) × Local) :=
  (legs.subtypeEquiv (fun _ => Iff.rfl)).trans <|
    (Equiv.subtypeSum (p := fun leg : External ⊕ (↥S × Local) => Sum.map id Prod.fst leg ∈ B)).trans <|
      Equiv.sumCongr ((Equiv.refl External).subtypeEquiv fun _ => Finset.mem_toLeft.symm)
        (Equiv.prodSubtypeFstEquivSubtypeProd.trans
          ((componentInteractionEquiv B).prodCongr (Equiv.refl Local)))

end

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

private theorem ExternalInsertionDiagram.mem_component_iff_partner
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) (p : Fin (2 * (2 * S.card + E))) :
    (FiniteIndex.singletonBlockVertex (r := 2)) p ∈ B.1 ↔
      (FiniteIndex.singletonBlockVertex (r := 2)) (d.pairing.partner p) ∈ B.1 := by
  rw [← d.vertexGraph.componentBlock_eq_iff_mem B.2,
    ← d.vertexGraph.componentBlock_eq_iff_mem B.2]
  have h := d.pairing.vertexGraph_componentBlock_partner
    (FiniteIndex.singletonBlockVertex (r := 2)) p
  rw [← d.vertexGraph_eq_ordered] at h
  rw [h]

/-- Every connected component contains an even number of external insertions. -/
theorem ExternalInsertionDiagram.externalSector_card_even {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Even (Finset.toLeft
      (B : Finset (ExternalInsertionVertex E S))).card := by
  classical
  let P := d.pairing.restrictAlongEquiv _ (d.mem_component_iff_partner B)
    (componentLegDataEquiv (FiniteIndex.singletonBlockEquiv (r := 2) E S) B.1)
  simpa only [Fintype.card_coe] using P.even_card_left (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.even_mul.mpr (Or.inr (show Even 4 from ⟨2, rfl⟩)))

/-- All blocks of the induced external partition have even cardinality. -/
theorem ExternalInsertionDiagram.externalComponentPartition_block_card_even
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : Finset (Fin (2 * E)))
    (hB : B ∈ (externalComponentPartition d.vertexGraph).parts) :
    Even B.card := by
  classical
  obtain ⟨e, -, he⟩ :=
    (externalComponentPartition d.vertexGraph).part_surjOn hB
  rw [← he]
  rw [externalComponentPartition_part_eq_toLeft_componentBlock d.vertexGraph e]
  exact d.externalSector_card_even
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩

/-- In a quartic diagram with exactly two one-legged external insertions,
the two external vertices necessarily lie in the same component.

This holds even if separate pure-vacuum components are present. -/
theorem ExternalInsertionDiagram.allExternalVerticesConnected_two
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S) :
    AllExternalVerticesConnected d.vertexGraph := by
  apply (allExternalVerticesConnected_iff_reachable_anchor
    d.vertexGraph (0 : Fin 2)).2
  intro e
  fin_cases e
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.reachable_finTwo_of_even_left_components
      d.vertexGraph d.externalSector_card_even

/-- For exactly two external insertions, a diagram is fully connected
if and only if it has no vacuum component. This need not hold for four
or more external insertions. -/
theorem ExternalInsertionDiagram.preconnected_iff_hasNoVacuumComponent_two
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S) :
    d.vertexGraph.Preconnected ↔ HasNoVacuumComponent d.vertexGraph := by
  rw [preconnected_iff_hasNoVacuumComponent_and_allExternalVerticesConnected]
  simp [d.allExternalVerticesConnected_two]

/-- The local external-sector parameter: half the number of one-legged external insertions
carried by one connected component. -/
noncomputable abbrev ExternalInsertionDiagram.externalPairCount {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) : ℕ :=
  (Finset.toLeft
    (B : Finset (ExternalInsertionVertex E S))).card / 2


/-- A pure-vacuum connected component has no local external pairs. -/
theorem ExternalInsertionDiagram.externalPairCount_eq_zero_of_vacuum
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (hB : ComponentIsVacuum (B : Finset (ExternalInsertionVertex E S))) :
    d.externalPairCount B = 0 := by
  have hEmpty : B.1.toLeft = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => hB ⟨e, Finset.mem_toLeft.mp he⟩
  simp [ExternalInsertionDiagram.externalPairCount, hEmpty]

/-- The canonical order-preserving shuffle of component-local external insertions into the
ambient external-insertion order. -/
noncomputable def ExternalInsertionDiagram.componentExternalShuffle
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts => 2 * d.externalPairCount B)
      (2 * E) :=
  d.vertexGraph.componentPartition.shuffleOfFibers Sum.inl (fun _ => Finset.mem_univ _)
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft))
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono)


@[simp]
theorem ExternalInsertionDiagram.componentExternalShuffle_slotEquiv_apply
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (e : Fin (2 * d.externalPairCount B)) :
    d.componentExternalShuffle.slotEquiv ⟨B, e⟩ =
      ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 := by
  rfl


/-- The ambient external slots occupied by a full-graph component's
canonical external shuffle are exactly the external vertices of that
component. This is the graph-side occupied-slot identity used for
fermionic source-partition sign comparison. -/
theorem ExternalInsertionDiagram.componentExternalShuffle_blockSlotSet
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    d.componentExternalShuffle.blockSlotSet B =
      (B.1 : Finset (ExternalInsertionVertex E S)).toLeft := by
  classical
  ext e
  simp only [FamilySlotShuffleTo.blockSlotSet, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rw [d.componentExternalShuffle_slotEquiv_apply] at hi
    simpa [hi] using ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) i).2
  · intro he
    refine ⟨(B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).symm ⟨e, he⟩, ?_⟩
    simp [d.componentExternalShuffle_slotEquiv_apply]

/-- Reindex the flattened legs of one component as the flattened legs of its local
external-insertion diagram. -/
private noncomputable def ExternalInsertionDiagram.componentBlockLegEquiv
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    {leg : Fin (2 * (2 * S.card + E)) //
      (FiniteIndex.singletonBlockVertex (r := 2)) leg ∈ B.1} ≃
      Fin (2 * (2 * (interactionSector
        (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B)) :=
  (componentLegDataEquiv (FiniteIndex.singletonBlockEquiv (r := 2) E S) B.1).trans <|
    (Equiv.sumCongr (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv (Equiv.refl _)).symm.trans <|
      (FiniteIndex.singletonBlockEquiv (r := 2) (d.externalPairCount B)
        (interactionSector
          (B : Finset (ExternalInsertionVertex E S)))).symm

/-- The component-local leg embeddings, taken over every connected component, form the canonical
order-preserving family shuffle onto the full ambient flattened-leg enumeration. -/
noncomputable def ExternalInsertionDiagram.componentLegShuffle
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (2 * (interactionSector
          (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))
      (2 * (2 * S.card + E)) :=
  d.vertexGraph.componentPartition.shuffleOfFibers
    (FiniteIndex.singletonBlockVertex (r := 2)) (fun _ => Finset.mem_univ _)
    (fun B => (d.componentBlockLegEquiv B).symm) (fun B => by
    apply FiniteIndex.singletonBlockMap_strictMono
      (interactionSector_subset B.1) _
      (fun e => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B) e).1)
      (fun _ _ h => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono h)
    · intro e
      change ((d.componentBlockLegEquiv B).symm (FiniteIndex.singletonIndex (r := 2) _ _ e)).1 = _
      simp only [ExternalInsertionDiagram.componentBlockLegEquiv, FiniteIndex.singletonIndex,
        Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
    · intro v l
      change ((d.componentBlockLegEquiv B).symm (FiniteIndex.blockIndex (r := 2) v l)).1 = _
      simp only [ExternalInsertionDiagram.componentBlockLegEquiv, FiniteIndex.blockIndex,
        Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl)

/-- On an external slot, the component leg embedding is the ambient external slot selected by
the component's increasing external-sector order. -/
@[simp]
theorem ExternalInsertionDiagram.componentLegShuffle_singletonIndex
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) (e : Fin (2 * d.externalPairCount B)) :
    d.componentLegShuffle.slotEquiv ⟨B,
        FiniteIndex.singletonIndex (r := 2) (d.externalPairCount B)
          (interactionSector B.1) e⟩ =
      FiniteIndex.singletonIndex (r := 2) E S ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 := by
  change ((d.componentBlockLegEquiv B).symm _).1 = _
  simp only [ExternalInsertionDiagram.componentBlockLegEquiv, FiniteIndex.singletonIndex,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl

/-- On an interaction slot, the component leg embedding is the corresponding ambient interaction
vertex and local quartic leg. -/
@[simp]
theorem ExternalInsertionDiagram.componentLegShuffle_blockIndex
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (v : ↥(interactionSector
      (B : Finset (ExternalInsertionVertex E S)))) (l : Fin 4) :
    d.componentLegShuffle.slotEquiv ⟨B,
        FiniteIndex.blockIndex (r := 2) (E := d.externalPairCount B) v l⟩ =
      FiniteIndex.blockIndex (r := 2) (E := E)
        ⟨v.1, interactionSector_subset
          (B : Finset (ExternalInsertionVertex E S)) v.2⟩ l := by
  change ((d.componentBlockLegEquiv B).symm _).1 = _
  simp only [ExternalInsertionDiagram.componentBlockLegEquiv, FiniteIndex.blockIndex,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl

/-- Restrict one connected component to a standalone external-insertion diagram on its local
external and interaction sectors. -/
noncomputable def ExternalInsertionDiagram.restrictComponent {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel (d.externalPairCount B) N
      (interactionSector
        (B : Finset (ExternalInsertionVertex E S))) :=
  ExternalInsertionDiagram.ofData
    (fun e => d.externalLabel ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
    (fun v => d.vertexLabel ⟨v.1, interactionSector_subset
      (B : Finset (ExternalInsertionVertex E S)) v.2⟩)
    (d.pairing.restrictAlongEquiv _ (d.mem_component_iff_partner B) (d.componentBlockLegEquiv B))

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem ExternalInsertionDiagram.componentLegShuffle_restrictComponent_partner
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))) :
    d.componentLegShuffle.slotEquiv ⟨B, (d.restrictComponent B).pairing.partner p⟩ =
      d.pairing.partner (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
  change ((d.componentBlockLegEquiv B).symm _).1 = d.pairing.partner ((d.componentBlockLegEquiv B).symm p).1
  simp only [ExternalInsertionDiagram.restrictComponent, ofData_pairing,
    PairingOn.restrictAlongEquiv_partner_symm_val]

/-- The restricted diagram has the induced graph of its ambient component and is connected. -/
theorem ExternalInsertionDiagram.restrictComponent_preconnected
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    (d.restrictComponent B).vertexGraph.Preconnected := by
  classical
  let T := interactionSector B.1
  let vLeft : Fin (2 * d.externalPairCount B) ≃
      {v : Fin (2 * E) // (Sum.inl v : ExternalInsertionVertex E S) ∈ B.1} :=
    (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft)
  let vRight := (componentInteractionEquiv B.1).symm
  let vEquiv : ExternalInsertionVertex (d.externalPairCount B) T ≃ ↥B.1 :=
    (Equiv.sumCongr vLeft vRight).trans
      (Equiv.subtypeSum (p := fun v : ExternalInsertionVertex E S => v ∈ B.1)).symm
  have hv (p : Fin (2 * (2 * T.card + d.externalPairCount B))) :
      (vEquiv ((FiniteIndex.singletonBlockVertex (r := 2)) p)).1 =
        (FiniteIndex.singletonBlockVertex (r := 2)) (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
    cases p using FiniteIndex.singletonBlock_cases (r := 2) (S := T) (E := d.externalPairCount B)
    · rw [d.componentLegShuffle_singletonIndex, FiniteIndex.singletonBlockVertex_singletonIndex,
        FiniteIndex.singletonBlockVertex_singletonIndex]
      rfl
    · rw [d.componentLegShuffle_blockIndex, FiniteIndex.singletonBlockVertex_blockIndex,
        FiniteIndex.singletonBlockVertex_blockIndex]
      rfl
  have iso : (d.restrictComponent B).vertexGraph ≃g
      d.vertexGraph.induce (↑B.1 : Set (ExternalInsertionVertex E S)) := by
    simp only [ExternalInsertionDiagram.vertexGraph_eq_ordered,
      ExternalInsertionDiagram.restrictComponent, ofData_pairing]
    exact d.pairing.vertexGraphRestrictAlongEquivIso
      (s := (↑B.1 : Set (ExternalInsertionVertex E S))) (FiniteIndex.singletonBlockVertex (r := 2))
      (FiniteIndex.singletonBlockVertex (r := 2)) (d.mem_component_iff_partner B)
      (d.componentBlockLegEquiv B) vEquiv (fun p => (hv p).symm)
  obtain ⟨v, -, hvB⟩ := d.vertexGraph.componentPartition.part_surjOn B.2
  exact iso.preconnected_iff.mpr (hvB ▸ (d.vertexGraph.connected_induce_componentBlock v).preconnected)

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
      (FiniteIndex.singletonBlockEquiv (r := 2) (d.externalPairCount B) (interactionSector B.1)).symm
  refine FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(interactionSector B.1)) (L := fun _ _ => Fin 4)
    (κ := Fin N) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => by decide) (fun _ v => v.1) ?_ ?_ ?_
  · intro B C _ p q
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.singletonIndex (r := 2) _ _ q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonIndex (r := 2) _ _ p⟩ ↔ _
    simp only [d.componentLegShuffle_singletonIndex, d.componentExternalShuffle_slotEquiv_apply,
      Fin.lt_def, FiniteIndex.singletonIndex_val]
  · intro B C p v q
    change d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonIndex (r := 2) _ _ p⟩ <
      d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := 2) v q⟩
    rw [d.componentLegShuffle_singletonIndex, d.componentLegShuffle_blockIndex]
    exact FiniteIndex.singletonIndex_lt_blockIndex _ _ _
  · intro B C hBC v w p q
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := 2) w q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := 2) v p⟩ ↔ _
    rw [d.componentLegShuffle_blockIndex, d.componentLegShuffle_blockIndex,
      FiniteIndex.blockIndex_lt_iff]
    -- Distinct components cannot share an ambient vertex, so the local leg tie-break drops out.
    have hne : w.1 ≠ v.1 := by
      intro h
      exact hBC (interactionSector_component_unique d.vertexGraph
        ⟨v.1, interactionSector_subset B.1 v.2⟩ B C v.2 (h ▸ w.2))
    simp only [Subtype.mk.injEq, hne, false_and, or_false]
    rfl

end Common
end SecondQuantization
