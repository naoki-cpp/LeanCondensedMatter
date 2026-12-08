import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.InvolutionCard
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
the shared external-component layer. This module supplies domain-specific leg reindexing and the
canonical family shuffle formed by all component leg embeddings.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

section

variable {External Vertex Local : Type}

/-- The vertex incident to an unflattened external-or-interaction leg. -/
def componentLegVertex {S : Finset Vertex} :
    External ⊕ (↥S × Local) → External ⊕ ↥S
  | .inl e => .inl e
  | .inr p => .inr p.1

/-- Legs incident to a finite component split into its external vertices and its interaction
vertices paired with their local-leg data. -/
noncomputable def componentLegDataEquiv
    {S : Finset Vertex} (B : Finset (External ⊕ ↥S)) :
    {leg : External ⊕ (↥S × Local) // componentLegVertex leg ∈ B} ≃
      ↥(Finset.toLeft B) ⊕ (↥(interactionSector B) × Local) := by
  let eLeft :
      {e : External // (Sum.inl e : External ⊕ ↥S) ∈ B} ≃
        ↥(Finset.toLeft B) :=
    (Equiv.refl External).subtypeEquiv fun _ => Finset.mem_toLeft.symm
  let eVertex :
      {v : ↥S // (Sum.inr v : External ⊕ ↥S) ∈ B} ≃
        ↥(interactionSector B) :=
    (Equiv.subtypeEquivRight fun v : ↥S =>
      (mem_interactionSector_subtype B v).symm).trans
      (Equiv.subtypeSubtypeEquivSubtype fun hv => interactionSector_subset B hv)
  let eRight :
      {p : ↥S × Local // (Sum.inr p.1 : External ⊕ ↥S) ∈ B} ≃
        ↥(interactionSector B) × Local :=
    (Equiv.prodSubtypeFstEquivSubtypeProd).trans
      (Equiv.prodCongr eVertex (Equiv.refl Local))
  exact (Equiv.subtypeSum
    (p := fun leg : External ⊕ (↥S × Local) => componentLegVertex leg ∈ B)).trans
      (Equiv.sumCongr eLeft eRight)

/-- If a component contains no external vertex, its legs are exactly its interaction vertices paired
with their local-leg data. -/
noncomputable def vacuumComponentLegDataEquiv
    {S : Finset Vertex} (B : Finset (External ⊕ ↥S))
    (hVac : ComponentIsVacuum B) :
    {leg : External ⊕ (↥S × Local) // componentLegVertex leg ∈ B} ≃
      ↥(interactionSector B) × Local := by
  letI : IsEmpty ↥(Finset.toLeft B) :=
    ⟨fun e => hVac ⟨e.1, Finset.mem_toLeft.1 e.2⟩⟩
  exact (componentLegDataEquiv B).trans (Equiv.emptySum _ _)

end

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- A flattened leg belongs to `B` when the component block of its incident vertex is `B`. -/
def ExternalInsertionDiagram.legInComponent {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : Finset (ExternalInsertionVertex E S))
    (leg : Fin (2 * (2 * S.card + E))) : Prop :=
  d.vertexGraph.componentBlock (externalInsertionVertexOfLeg leg) = B

/-- For an actual component-partition part, a leg belongs to the component exactly when its incident
vertex belongs to that part. -/
theorem ExternalInsertionDiagram.legInComponent_iff_vertex_mem {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    {B : Finset (ExternalInsertionVertex E S)} (hB : B ∈ d.vertexGraph.componentPartition.parts)
    (leg : Fin (2 * (2 * S.card + E))) :
    d.legInComponent B leg ↔ externalInsertionVertexOfLeg leg ∈ B := by
  unfold ExternalInsertionDiagram.legInComponent
  exact d.vertexGraph.componentBlock_eq_iff_mem hB (externalInsertionVertexOfLeg leg)

/-- Reindex the flattened legs of one component by its external and interaction data. -/
private noncomputable def ExternalInsertionDiagram.componentBlockLegDataEquiv
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    {leg : Fin (2 * (2 * S.card + E)) //
      d.legInComponent (B : Finset (ExternalInsertionVertex E S)) leg} ≃
      ↥(Finset.toLeft
        (B : Finset (ExternalInsertionVertex E S))) ⊕
        (↥(interactionSector
          (B : Finset (ExternalInsertionVertex E S))) × Fin 4) :=
  ((externalInsertionLegEquiv E S).subtypeEquiv fun leg => by
      rw [d.legInComponent_iff_vertex_mem B.2 leg]
      unfold externalInsertionVertexOfLeg
      cases externalInsertionLegEquiv E S leg <;> rfl).trans
    (SecondQuantization.Common.componentLegDataEquiv
      (External := Fin (2 * E)) (Vertex := Fin N) (Local := Fin 4)
      (B := (B : Finset (ExternalInsertionVertex E S))))

/-- Component-leg membership is invariant under the pairing partner permutation. -/
theorem ExternalInsertionDiagram.legInComponent_partner_iff {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : Finset (ExternalInsertionVertex E S))
    (leg : Fin (2 * (2 * S.card + E))) :
    d.legInComponent B leg ↔ d.legInComponent B (d.pairing.partner leg) := by
  unfold ExternalInsertionDiagram.legInComponent
  change
    (d.pairing.vertexGraph (externalInsertionVertexOfLeg (E := E))).componentBlock
        (externalInsertionVertexOfLeg leg) = B ↔
      (d.pairing.vertexGraph (externalInsertionVertexOfLeg (E := E))).componentBlock
        (externalInsertionVertexOfLeg (d.pairing.partner leg)) = B
  rw [d.pairing.vertexGraph_componentBlock_partner
    (externalInsertionVertexOfLeg (E := E)) leg]

/-- Every connected component contains an even number of external insertions. -/
theorem ExternalInsertionDiagram.externalSector_card_even {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Even (Finset.toLeft
      (B : Finset (ExternalInsertionVertex E S))).card := by
  classical
  let P := (d.pairing.restrict
    (d.legInComponent (B : Finset (ExternalInsertionVertex E S)))
    (d.legInComponent_partner_iff (B : Finset (ExternalInsertionVertex E S)))).transport
      (d.componentBlockLegDataEquiv B).symm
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
noncomputable def ExternalInsertionDiagram.externalPairCount {S : Finset (Fin N)}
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
  have hEmpty :
      (B : Finset (ExternalInsertionVertex E S)).toLeft = ∅ := by
    by_contra hNonempty
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hNonempty
    exact hB ⟨e, Finset.mem_toLeft.mp he⟩
  simp [ExternalInsertionDiagram.externalPairCount, hEmpty]

/-- Increasing reindexing of a component's ambient external insertions by its local external slots. -/
noncomputable def ExternalInsertionDiagram.externalSectorOrderIso {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) ≃o
      ↥(Finset.toLeft
        (B : Finset (ExternalInsertionVertex E S))) :=
  (Finset.toLeft
    (B : Finset (ExternalInsertionVertex E S))).orderIsoOfFin
      (by
        rw [ExternalInsertionDiagram.externalPairCount]
        exact (Nat.two_mul_div_two_of_even (d.externalSector_card_even B)).symm)

/-- The canonical order-preserving shuffle of component-local external insertions into the
ambient external-insertion order. -/
noncomputable def ExternalInsertionDiagram.componentExternalShuffle
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts => 2 * d.externalPairCount B)
      (2 * E) where
  slotEquiv :=
    (Equiv.sigmaCongrRight fun B : d.vertexGraph.componentPartition.parts =>
      (d.externalSectorOrderIso B).toEquiv).trans <|
      ((Equiv.subtypeUnivEquiv
        (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans <|
        d.vertexGraph.componentPartition.equivSigmaSubfinsets
          (Finset.univ : Finset (Fin (2 * E)))
          (fun e => (Sum.inl (e : Fin (2 * E)) :
            ExternalInsertionVertex E S))
          (fun _ => Finset.mem_univ _)
          (fun B => Finset.toLeft
            (B : Finset (ExternalInsertionVertex E S)))
          (fun _ => Finset.subset_univ _)
          (fun _ _ => Finset.mem_toLeft)).symm
  strictMono := fun B _ _ hef =>
    (d.externalSectorOrderIso B).strictMono hef

@[simp]
theorem ExternalInsertionDiagram.componentExternalShuffle_slotEquiv_apply
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (e : Fin (2 * d.externalPairCount B)) :
    d.componentExternalShuffle.slotEquiv ⟨B, e⟩ =
      (d.externalSectorOrderIso B e).1 := by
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
    simpa [hi] using (d.externalSectorOrderIso B i).2
  · intro he
    refine ⟨(d.externalSectorOrderIso B).symm ⟨e, he⟩, ?_⟩
    simp [d.componentExternalShuffle_slotEquiv_apply]

/-- Reindex the flattened legs of one component as the flattened legs of its local
external-insertion diagram. -/
noncomputable def ExternalInsertionDiagram.componentBlockLegEquiv
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    {leg : Fin (2 * (2 * S.card + E)) //
      d.legInComponent (B : Finset (ExternalInsertionVertex E S)) leg} ≃
      Fin (2 * (2 * (interactionSector
        (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B)) :=
  (d.componentBlockLegDataEquiv B).trans <|
    (Equiv.sumCongr (d.externalSectorOrderIso B).toEquiv (Equiv.refl _)).symm.trans <|
      (externalInsertionLegEquiv (d.externalPairCount B)
        (interactionSector
          (B : Finset (ExternalInsertionVertex E S)))).symm

/-- A component in the flattened description is the same vertex subset in
the intrinsic description. -/
private theorem ExternalInsertionDiagram.vertexDiagram_component_mem {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    B.1 ∈ (ExternalInsertionDiagram.vertexDiagramEquiv d).1.vertexGraph.componentPartitionOn.parts := by
  rw [d.vertexDiagram_componentPartition]
  exact B.2

/-- Convert the old local flat leg numbers to the legs of the actual
component restriction of the intrinsic diagram. -/
private noncomputable def ExternalInsertionDiagram.componentVertexLegEquiv
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B)) ≃
      (Σ v : ↥B.1, Sum.elim (fun _ : ExternalLabel => PUnit)
        (fun _ : InternalLabel => Fin 4)
        (((ExternalInsertionDiagram.vertexDiagramEquiv d).1.restrictComponent
          (d.vertexDiagram_component_mem B)).vertexLabel v)) := by
  let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
  let hB := d.vertexDiagram_component_mem B
  let e := d.vertexDiagramLegEquiv.subtypeEquiv (p := d.legInComponent B.1)
    (q := fun p => p.1.1 ∈ B.1) (fun i => by
      rw [d.vertexDiagramLegEquiv_vertex, d.legInComponent_iff_vertex_mem B.2])
  let f : {p : (Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          (D.vertexLabel v)) // p.1.1 ∈ B.1} ≃
      (Σ v : ↥B.1, Sum.elim (fun _ : ExternalLabel => PUnit)
        (fun _ : InternalLabel => Fin 4) ((D.restrictComponent hB).vertexLabel v)) :=
    { toFun := fun p => ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩
      invFun := fun p => ⟨D.includeLeg (D.vertexGraph.componentPartitionOn.le hB) p, p.1.2⟩
      left_inv := by rintro ⟨⟨⟨v, hv⟩, l⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨v, h⟩, l⟩; rfl }
  exact (d.componentBlockLegEquiv B).symm.trans (e.trans f)

/-- The local-to-ambient leg inclusion commutes with the coordinate change. -/
private theorem ExternalInsertionDiagram.componentVertexLegEquiv_include
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
    D.includeLeg (D.vertexGraph.componentPartitionOn.le (d.vertexDiagram_component_mem B))
        (d.componentVertexLegEquiv B p) =
      d.vertexDiagramLegEquiv ((d.componentBlockLegEquiv B).symm p).1 := by
  rfl

/-- Restrict one connected component to a standalone external-insertion diagram on its local
external and interaction sectors. -/
noncomputable def ExternalInsertionDiagram.restrictComponent {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel (d.externalPairCount B) N
      (interactionSector
        (B : Finset (ExternalInsertionVertex E S))) where
  externalLabel e := d.externalLabel (d.externalSectorOrderIso B e).1
  vertexLabel v :=
    d.vertexLabel ⟨v.1, interactionSector_subset
      (B : Finset (ExternalInsertionVertex E S)) v.2⟩
  pairing :=
    ((ExternalInsertionDiagram.vertexDiagramEquiv d).1.restrictComponent
      (d.vertexDiagram_component_mem B)).pairing.transport (d.componentVertexLegEquiv B)

/-- The intrinsic restriction agrees exactly with the legacy local flat
pairing. This compatibility is used only by consumers still in flat coordinates. -/
theorem ExternalInsertionDiagram.restrictComponent_pairing
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    (d.restrictComponent B).pairing =
      d.pairing.restrictAlongEquiv (d.legInComponent B.1)
        (d.legInComponent_partner_iff B.1) (d.componentBlockLegEquiv B) := by
  symm
  apply d.pairing.restrictAlongEquiv_eq
  intro p
  let D := (ExternalInsertionDiagram.vertexDiagramEquiv d).1
  let hB := d.vertexDiagram_component_mem B
  let e := d.componentVertexLegEquiv B
  let f := d.vertexDiagramLegEquiv
  have hp := D.restrictComponent_partner hB (e p)
  rw [d.componentVertexLegEquiv_include] at hp
  have hlocal : e ((d.restrictComponent B).pairing.partner p) =
      (D.restrictComponent hB).pairing.partner (e p) := by
    change e (((D.restrictComponent hB).pairing.transport e).partner p) = _
    rw [PairingOn.transport_partner, Equiv.apply_symm_apply]
  rw [← hlocal, d.componentVertexLegEquiv_include] at hp
  change D.pairing.partner (f ((d.componentBlockLegEquiv B).symm p).1) = _ at hp
  have hpair : D.pairing = d.pairing.transport f.symm := d.vertexDiagram_pairing
  rw [hpair, PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply] at hp
  exact f.injective hp

/-- Embed a flattened leg of a restricted component into the ambient diagram's fixed flattened-leg
enumeration. -/
noncomputable def ExternalInsertionDiagram.componentDiagramLeg {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B)) →
      Fin (2 * (2 * S.card + E)) :=
  fun p => ((d.componentBlockLegEquiv B).symm p).1

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem ExternalInsertionDiagram.componentDiagramLeg_restrictComponent_pairing_partner
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))) :
    d.componentDiagramLeg B ((d.restrictComponent B).pairing.partner p) =
      d.pairing.partner (d.componentDiagramLeg B p) := by
  rw [d.restrictComponent_pairing]
  simpa [ExternalInsertionDiagram.componentDiagramLeg] using
    d.pairing.restrictAlongEquiv_partner_symm_val
      (d.legInComponent (B : Finset (ExternalInsertionVertex E S)))
      (fun i => d.legInComponent_partner_iff
        (B : Finset (ExternalInsertionVertex E S)) i)
      (d.componentBlockLegEquiv B) p

/-- On an external slot, the component leg embedding is the ambient external slot selected by
the component's increasing external-sector order. -/
@[simp]
theorem ExternalInsertionDiagram.componentDiagramLeg_external
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) (e : Fin (2 * d.externalPairCount B)) :
    d.componentDiagramLeg B
        (externalInsertionExternalLeg (d.externalPairCount B)
          (interactionSector
            (B : Finset (ExternalInsertionVertex E S))) e) =
      externalInsertionExternalLeg E S (d.externalSectorOrderIso B e).1 := by
  simp [ExternalInsertionDiagram.componentDiagramLeg,
    ExternalInsertionDiagram.componentBlockLegEquiv,
    ExternalInsertionDiagram.componentBlockLegDataEquiv,
    componentLegDataEquiv, externalInsertionExternalLeg]; rfl

/-- On an interaction slot, the component leg embedding is the corresponding ambient interaction
vertex and local quartic leg. -/
@[simp]
theorem ExternalInsertionDiagram.componentDiagramLeg_interaction
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (v : ↥(interactionSector
      (B : Finset (ExternalInsertionVertex E S)))) (l : Fin 4) :
    d.componentDiagramLeg B
        (externalInsertionInteractionLeg (E := d.externalPairCount B) v l) =
      externalInsertionInteractionLeg (E := E)
        ⟨v.1, interactionSector_subset
          (B : Finset (ExternalInsertionVertex E S)) v.2⟩ l := by
  simp [ExternalInsertionDiagram.componentDiagramLeg,
    ExternalInsertionDiagram.componentBlockLegEquiv,
    ExternalInsertionDiagram.componentBlockLegDataEquiv,
    componentLegDataEquiv, externalInsertionInteractionLeg]; rfl

/-- The component-local leg embeddings, taken over every connected component, form the canonical
order-preserving family shuffle onto the full ambient flattened-leg enumeration. -/
noncomputable def ExternalInsertionDiagram.componentLegShuffle
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (2 * (interactionSector
          (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))
      (2 * (2 * S.card + E)) where
  slotEquiv :=
    (Equiv.sigmaCongrRight fun B : d.vertexGraph.componentPartition.parts =>
      (d.componentBlockLegEquiv B).symm.trans
        (Equiv.subtypeEquivRight fun leg => by
          constructor
          · intro h
            exact Subtype.ext h
          · intro h
            exact congrArg Subtype.val h)).trans <|
      Equiv.sigmaFiberEquiv (fun leg : Fin (2 * (2 * S.card + E)) =>
        (⟨d.vertexGraph.componentBlock (externalInsertionVertexOfLeg leg),
          d.vertexGraph.componentBlock_mem_componentPartition _⟩ :
          d.vertexGraph.componentPartition.parts))
  strictMono := fun B => by
    change StrictMono (fun p => d.componentDiagramLeg B p)
    exact externalInsertionLegMap_strictMono
      (interactionSector_subset (B : Finset (ExternalInsertionVertex E S)))
      (d.componentDiagramLeg B) (fun e => (d.externalSectorOrderIso B e).1)
      (fun _ _ h => (d.externalSectorOrderIso B).strictMono h)
      (d.componentDiagramLeg_external B) (d.componentDiagramLeg_interaction B)

@[simp]
theorem ExternalInsertionDiagram.componentLegShuffle_slotEquiv_apply
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))) :
    d.componentLegShuffle.slotEquiv ⟨B, p⟩ = d.componentDiagramLeg B p :=
  rfl

end Common
end SecondQuantization
