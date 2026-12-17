import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleInversions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets

set_option linter.style.header false

/-!
# Restriction to external/internal graph components

Each component restricts to its vertices and their partner-closed leg fiber.
The increasing restriction preserves external and interaction slots, including
an empty external sector for vacuum components. The underlying simple graph
determines components; the pairing retains loops and parallel contractions.
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

open SecondQuantization.Common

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

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ}

private theorem mem_component_iff_partner
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) (p : Fin (2 * (r * S.card + E))) :
    (FiniteIndex.singletonBlockVertex (r := r)) p ∈ B.1 ↔
      (FiniteIndex.singletonBlockVertex (r := r)) (d.pairing.partner p) ∈ B.1 := by
  have h := d.pairing.vertexGraph_componentBlock_partner
    (FiniteIndex.singletonBlockVertex (r := r)) p
  rw [← d.vertexGraph_eq_ordered] at h
  simp only [← d.vertexGraph.componentBlock_eq_iff_mem B.2, h]

/-- Every connected component contains an even number of external insertions. -/
theorem externalSector_card_even {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Even (Finset.toLeft
      (B : Finset ((Fin (2 * E) ⊕ ↥S)))).card := by
  classical
  let P := d.pairing.restrictAlongEquiv _ (d.mem_component_iff_partner B)
    (componentLegDataEquiv (FiniteIndex.singletonBlockEquiv (r := r) E S) B.1)
  simpa only [Fintype.card_coe] using P.even_card_left (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.even_mul.mpr (Or.inr (even_two_mul r)))

/-- All blocks of the induced external partition have even cardinality. -/
theorem externalComponentPartition_block_card_even
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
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

/-- In an even-valence diagram with exactly two one-legged external insertions,
the two external vertices necessarily lie in the same component.

This holds even if separate pure-vacuum components are present. -/
theorem allExternalVerticesConnected_two
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel 1 N S) :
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
theorem preconnected_iff_hasNoVacuumComponent_two
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel 1 N S) :
    d.vertexGraph.Preconnected ↔ HasNoVacuumComponent d.vertexGraph := by
  rw [preconnected_iff_hasNoVacuumComponent_and_allExternalVerticesConnected]
  simp [d.allExternalVerticesConnected_two]

/-- The local external-sector parameter: half the number of one-legged external insertions
carried by one connected component. -/
noncomputable abbrev externalPairCount {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) : ℕ :=
  (Finset.toLeft
    (B : Finset ((Fin (2 * E) ⊕ ↥S)))).card / 2


/-- A pure-vacuum connected component has no local external pairs. -/
theorem externalPairCount_eq_zero_of_vacuum
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (hB : ComponentIsVacuum (B : Finset ((Fin (2 * E) ⊕ ↥S)))) :
    d.externalPairCount B = 0 := by
  have hEmpty : B.1.toLeft = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => hB ⟨e, Finset.mem_toLeft.mp he⟩
  simp [VertexDiagram.EvenBlocks.externalPairCount, hEmpty]

/-- The canonical order-preserving shuffle of component-local external insertions into the
ambient external-insertion order. -/
noncomputable def componentExternalShuffle
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts => 2 * d.externalPairCount B)
      (2 * E) :=
  d.vertexGraph.componentPartition.shuffleOfFibers Sum.inl (fun _ => Finset.mem_univ _)
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft))
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono)


/-- The occupied external slots of a component are exactly its external vertices. -/
theorem componentExternalShuffle_blockSlotSet
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    d.componentExternalShuffle.blockSlotSet B =
      (B.1 : Finset ((Fin (2 * E) ⊕ ↥S))).toLeft := by
  classical
  ext e
  let o := (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv
  change e ∈ Finset.univ.image ((Subtype.val : ↥B.1.toLeft → _) ∘ o) ↔ _
  simp only [mem_image_univ_iff_mem_range, o.surjective.range_comp,
    Subtype.range_coe_subtype, Set.mem_ofPred_eq]

/-- The increasing inclusion of the component's flattened legs into the ambient
leg fiber. Its vertex map preserves physical slots and local leg indices. -/
private noncomputable def componentBlockLegEquiv
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * (r * (interactionSector B.1).card + d.externalPairCount B)) ≃
      {leg : Fin (2 * (r * S.card + E)) //
        (FiniteIndex.singletonBlockVertex (r := r)) leg ∈ B.1} :=
  (FiniteIndex.singletonBlockEquiv (r := r) (d.externalPairCount B)
    (interactionSector B.1)).trans <|
    (Equiv.sumCongr (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv (Equiv.refl _)).trans <|
      (componentLegDataEquiv (FiniteIndex.singletonBlockEquiv (r := r) E S) B.1).symm

/-- The component-local leg inclusions form a shuffle onto the ambient flattened legs. -/
noncomputable def componentLegShuffle
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (r * (interactionSector B.1).card + d.externalPairCount B))
      (2 * (r * S.card + E)) :=
  d.vertexGraph.componentPartition.shuffleOfFibers
    (FiniteIndex.singletonBlockVertex (r := r)) (fun _ => Finset.mem_univ _)
    (d.componentBlockLegEquiv) (fun B => by
      refine FiniteIndex.singletonBlockMap_strictMono (interactionSector_subset B.1) _ _
        (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono ?_ ?_
      · intro e
        simp only [VertexDiagram.EvenBlocks.componentBlockLegEquiv, FiniteIndex.singletonIndex,
          Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      · intro v l
        simp only [VertexDiagram.EvenBlocks.componentBlockLegEquiv, FiniteIndex.blockIndex,
          Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl)

/-- An external leg uses the increasing enumeration of the component's external sector. -/
@[simp]
theorem componentLegShuffle_singletonIndex
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) (e : Fin (2 * d.externalPairCount B)) :
    d.componentLegShuffle.slotEquiv ⟨B,
        FiniteIndex.singletonIndex (r := r) (d.externalPairCount B) (interactionSector B.1) e⟩ =
      FiniteIndex.singletonIndex (r := r) E S ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 := by
  change (d.componentBlockLegEquiv B _).1 = _
  simp only [VertexDiagram.EvenBlocks.componentBlockLegEquiv, FiniteIndex.singletonIndex,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- An interaction leg retains its original interaction vertex and local leg index. -/
@[simp]
theorem componentLegShuffle_blockIndex
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (v : ↥(interactionSector B.1)) (l : Fin (2 * r)) :
    d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) (E := d.externalPairCount B) v l⟩ =
      FiniteIndex.blockIndex (r := r) (E := E)
        ⟨v.1, interactionSector_subset B.1 v.2⟩ l := by
  change (d.componentBlockLegEquiv B _).1 = _
  simp only [VertexDiagram.EvenBlocks.componentBlockLegEquiv, FiniteIndex.blockIndex,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Restrict one connected component to a standalone external-insertion diagram on its local
external and interaction sectors. -/
noncomputable def restrictComponent {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (d.externalPairCount B) N
      (interactionSector
        (B : Finset ((Fin (2 * E) ⊕ ↥S)))) :=
  VertexDiagram.EvenBlocks.ofData
    (fun e => d.externalLabel ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
    (fun v => d.vertexLabel ⟨v.1, interactionSector_subset
      (B : Finset ((Fin (2 * E) ⊕ ↥S))) v.2⟩)
    (d.pairing.restrictAlongEquiv _ (d.mem_component_iff_partner B) (d.componentBlockLegEquiv B).symm)

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem componentLegShuffle_restrictComponent_partner
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (r * (interactionSector
      (B : Finset ((Fin (2 * E) ⊕ ↥S)))).card + d.externalPairCount B))) :
    d.componentLegShuffle.slotEquiv ⟨B, (d.restrictComponent B).pairing.partner p⟩ =
      d.pairing.partner (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
  change (d.componentBlockLegEquiv B _).1 = d.pairing.partner (d.componentBlockLegEquiv B p).1
  simpa only [VertexDiagram.EvenBlocks.restrictComponent, ofData_pairing, Equiv.symm_symm] using
    d.pairing.restrictAlongEquiv_partner_symm_val _ (d.mem_component_iff_partner B)
      (d.componentBlockLegEquiv B).symm p

/-- The restricted diagram has the induced graph of its ambient component and is connected. -/
theorem restrictComponent_preconnected
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    (d.restrictComponent B).vertexGraph.Preconnected := by
  classical
  let T := interactionSector B.1
  let vLeft : Fin (2 * d.externalPairCount B) ≃
      {v : Fin (2 * E) // (Sum.inl v : (Fin (2 * E) ⊕ ↥S)) ∈ B.1} :=
    (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft)
  let vRight := (componentInteractionEquiv B.1).symm
  let vEquiv : (Fin (2 * d.externalPairCount B) ⊕ ↥T) ≃ ↥B.1 :=
    (Equiv.sumCongr vLeft vRight).trans
      (Equiv.subtypeSum (p := fun v : (Fin (2 * E) ⊕ ↥S) => v ∈ B.1)).symm
  have hv (p : Fin (2 * (r * T.card + d.externalPairCount B))) :
      (vEquiv ((FiniteIndex.singletonBlockVertex (r := r)) p)).1 =
        (FiniteIndex.singletonBlockVertex (r := r)) (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
    cases p using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := d.externalPairCount B)
    · rw [d.componentLegShuffle_singletonIndex, FiniteIndex.singletonBlockVertex_singletonIndex,
        FiniteIndex.singletonBlockVertex_singletonIndex]
      rfl
    · rw [d.componentLegShuffle_blockIndex, FiniteIndex.singletonBlockVertex_blockIndex,
        FiniteIndex.singletonBlockVertex_blockIndex]
      rfl
  have iso : (d.restrictComponent B).vertexGraph ≃g
      d.vertexGraph.induce (↑B.1 : Set ((Fin (2 * E) ⊕ ↥S))) := by
    simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered,
      VertexDiagram.EvenBlocks.restrictComponent, ofData_pairing]
    exact d.pairing.vertexGraphRestrictAlongEquivIso
      (s := (↑B.1 : Set ((Fin (2 * E) ⊕ ↥S)))) (FiniteIndex.singletonBlockVertex (r := r))
      (FiniteIndex.singletonBlockVertex (r := r)) (d.mem_component_iff_partner B)
      (d.componentBlockLegEquiv B).symm vEquiv (fun p => (hv p).symm)
  obtain ⟨v, -, hvB⟩ := d.vertexGraph.componentPartition.part_surjOn B.2
  exact iso.preconnected_iff.mpr (hvB ▸ (d.vertexGraph.connected_induce_componentBlock v).preconnected)

/-- The total ordered inter-component inversion parity of the full component-leg shuffle is exactly
the parity of the external-only component shuffle. -/
theorem componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external
    {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.componentLegShuffle.orderedBlockInversionCount blockOrder % 2 =
      d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 := by
  classical
  let e (B : d.vertexGraph.componentPartition.parts) :
      (Fin (2 * d.externalPairCount B) ⊕ (Σ _ : ↥(interactionSector B.1), Fin (2 * r))) ≃
        Fin (2 * (r * (interactionSector B.1).card + d.externalPairCount B)) :=
    (Equiv.sumCongr (Equiv.refl (Fin (2 * d.externalPairCount B)))
      (Equiv.sigmaEquivProd (↥(interactionSector B.1)) (Fin (2 * r)))).trans
      (FiniteIndex.singletonBlockEquiv (r := r) (d.externalPairCount B) (interactionSector B.1)).symm
  refine FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_even_fibers
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (r * (interactionSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(interactionSector B.1)) (L := fun _ _ => Fin (2 * r))
    (κ := Fin N) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => by simpa using even_two_mul r) (fun _ v => v.1) ?_ ?_ ?_
  · intro B C _ p q
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonIndex (r := r) _ _ p⟩ ↔ _
    simp only [d.componentLegShuffle_singletonIndex, Fin.lt_def, FiniteIndex.singletonIndex_val]
    rfl
  · intro B C p v q
    change d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonIndex (r := r) _ _ p⟩ <
      d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := r) v q⟩
    rw [d.componentLegShuffle_singletonIndex, d.componentLegShuffle_blockIndex]
    exact FiniteIndex.singletonIndex_lt_blockIndex _ _ _
  · intro B C hBC v w p q
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := r) w q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) v p⟩ ↔ _
    rw [d.componentLegShuffle_blockIndex, d.componentLegShuffle_blockIndex,
      FiniteIndex.blockIndex_lt_iff]
    -- Distinct components cannot share an ambient vertex, so the local leg tie-break drops out.
    have hne : w.1 ≠ v.1 := by
      intro h
      exact hBC (interactionSector_component_unique d.vertexGraph
        ⟨v.1, interactionSector_subset B.1 v.2⟩ B C v.2 (h ▸ w.2))
    simp only [Subtype.mk.injEq, hne, false_and, or_false]
    rfl

end Combinatorics.VertexDiagram.EvenBlocks
