import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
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

/-- Both graph presentations have the same component partition on ambient vertices. -/
private theorem ExternalInsertionDiagram.nativeComponent_mem {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    B.1 ∈ d.1.vertexGraph.componentPartitionOn.parts := by
  classical
  obtain ⟨v, _, hv⟩ := d.vertexGraph.componentPartition.part_surjOn B.2
  have h : d.1.vertexGraph.componentBlockOn ⟨v, Finset.mem_univ v⟩ = B.1 := by
    rw [← hv]
    change d.1.vertexGraph.componentBlockOn ⟨v, Finset.mem_univ v⟩ =
      d.vertexGraph.componentBlock v
    ext x
    rw [SimpleGraph.mem_componentBlockOn, SimpleGraph.mem_componentBlock]
    constructor
    · rintro ⟨hx, hr⟩
      exact hr.map d.vertexDiagramGraphIso.toHom
    · intro hr
      exact ⟨Finset.mem_univ x, hr.map d.vertexDiagramGraphIso.symm.toHom⟩
  rw [← h]
  exact d.1.vertexGraph.componentPartitionOn.part_mem.2 (Finset.mem_univ v)

/-- Identify the restricted intrinsic legs with the ambient ordered legs in the same component. -/
private noncomputable def ExternalInsertionDiagram.nativeComponentLegEquiv
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    {p : Fin (2 * (2 * S.card + E)) // d.legInComponent B.1 p} ≃
      (Σ v : ↥B.1, Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
        ((d.1.restrictComponent (d.nativeComponent_mem B)).vertexLabel v)) :=
  (d.vertexDiagramLegEquiv.subtypeEquiv (fun p => by
    rw [d.legInComponent_iff_vertex_mem B.2, d.vertexDiagramLegEquiv_vertex])).trans
      (d.1.includeLegEquiv (d.1.vertexGraph.componentPartitionOn.le (d.nativeComponent_mem B))).symm

/-- Every connected component contains an even number of external insertions. -/
theorem ExternalInsertionDiagram.externalSector_card_even {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Even (Finset.toLeft
      (B : Finset (ExternalInsertionVertex E S))).card := by
  classical
  let P := (d.1.restrictComponent (d.nativeComponent_mem B)).pairing.transport
    ((d.componentBlockLegDataEquiv B).symm.trans (d.nativeComponentLegEquiv B))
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

/-- Restrict one connected component to a standalone external-insertion diagram on its local
external and interaction sectors. -/
noncomputable def ExternalInsertionDiagram.restrictComponent {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel (d.externalPairCount B) N
      (interactionSector
        (B : Finset (ExternalInsertionVertex E S))) :=
  ExternalInsertionDiagram.ofData
    (fun e => d.externalLabel (d.externalSectorOrderIso B e).1)
    (fun v => d.vertexLabel ⟨v.1, interactionSector_subset
      (B : Finset (ExternalInsertionVertex E S)) v.2⟩)
    ((d.1.restrictComponent (d.nativeComponent_mem B)).pairing.transport
      ((d.componentBlockLegEquiv B).symm.trans (d.nativeComponentLegEquiv B)))

/-- Embed a flattened leg of a restricted component into the ambient diagram's fixed flattened-leg
enumeration. -/
noncomputable def ExternalInsertionDiagram.componentDiagramLeg {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B)) →
      Fin (2 * (2 * S.card + E)) :=
  fun p => ((d.componentBlockLegEquiv B).symm p).1

private theorem ExternalInsertionDiagram.nativeComponentLegEquiv_include
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : {i : Fin (2 * (2 * S.card + E)) // d.legInComponent B.1 i}) :
    d.1.includeLeg (d.1.vertexGraph.componentPartitionOn.le (d.nativeComponent_mem B))
        (d.nativeComponentLegEquiv B p) = d.vertexDiagramLegEquiv p.1 := by
  unfold ExternalInsertionDiagram.nativeComponentLegEquiv
  rfl

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem ExternalInsertionDiagram.componentDiagramLeg_restrictComponent_pairing_partner
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector
      (B : Finset (ExternalInsertionVertex E S))).card + d.externalPairCount B))) :
    d.componentDiagramLeg B ((d.restrictComponent B).pairing.partner p) =
      d.pairing.partner (d.componentDiagramLeg B p) :=
  by
    let e := (d.componentBlockLegEquiv B).symm.trans (d.nativeComponentLegEquiv B)
    have h (i : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
        d.1.includeLeg (d.1.vertexGraph.componentPartitionOn.le (d.nativeComponent_mem B))
          (e i) = d.vertexDiagramLegEquiv (d.componentDiagramLeg B i) :=
      d.nativeComponentLegEquiv_include B _
    simp only [ExternalInsertionDiagram.restrictComponent, ExternalInsertionDiagram.ofData_pairing]
    change d.componentDiagramLeg B
      (((d.1.restrictComponent (d.nativeComponent_mem B)).pairing.transport e).partner p) = _
    apply d.vertexDiagramLegEquiv.injective
    rw [← h, PairingOn.transport_partner, Equiv.apply_symm_apply,
      ← d.1.restrictComponent_partner, h]
    simp only [ExternalInsertionDiagram.pairing, PairingOn.transport_partner,
      Equiv.apply_symm_apply]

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

/-- The intrinsic component is connected, and ordered leg transport preserves its graph. -/
theorem ExternalInsertionDiagram.restrictComponent_preconnected
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts) :
    (d.restrictComponent B).vertexGraph.Preconnected := by
  classical
  let T := interactionSector B.1
  let vLeft : Fin (2 * d.externalPairCount B) ≃
      {v : Fin (2 * E) // (Sum.inl v : ExternalInsertionVertex E S) ∈ B.1} :=
    (d.externalSectorOrderIso B).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft)
  let vRight : ↥T ≃ {v : ↥S // (Sum.inr v : ExternalInsertionVertex E S) ∈ B.1} :=
    ((Equiv.subtypeEquivRight fun v : ↥S =>
      (mem_interactionSector_subtype B.1 v).symm).trans
      (Equiv.subtypeSubtypeEquivSubtype fun hv => interactionSector_subset B.1 hv)).symm
  let vEquiv : ExternalInsertionVertex (d.externalPairCount B) T ≃ ↥B.1 :=
    (Equiv.sumCongr vLeft vRight).trans
      (Equiv.subtypeSum (p := fun v : ExternalInsertionVertex E S => v ∈ B.1)).symm
  have hv (p : Fin (2 * (2 * T.card + d.externalPairCount B))) :
      (vEquiv (externalInsertionVertexOfLeg p)).1 =
        externalInsertionVertexOfLeg (d.componentDiagramLeg B p) := by
    obtain ⟨l, rfl⟩ := (externalInsertionLegEquiv (d.externalPairCount B) T).symm.surjective p
    rcases l with a | ⟨v, k⟩
    · change (vEquiv (externalInsertionVertexOfLeg
          (externalInsertionExternalLeg (d.externalPairCount B) T a))).1 =
        externalInsertionVertexOfLeg
          (d.componentDiagramLeg B (externalInsertionExternalLeg (d.externalPairCount B) T a))
      rw [d.componentDiagramLeg_external, externalInsertionVertexOfLeg_externalLeg,
        externalInsertionVertexOfLeg_externalLeg]
      rfl
    · change (vEquiv (externalInsertionVertexOfLeg
          (externalInsertionInteractionLeg (E := d.externalPairCount B) v k))).1 =
        externalInsertionVertexOfLeg
          (d.componentDiagramLeg B (externalInsertionInteractionLeg (E := d.externalPairCount B) v k))
      rw [d.componentDiagramLeg_interaction, externalInsertionVertexOfLeg_interactionLeg,
        externalInsertionVertexOfLeg_interactionLeg]
      rfl
  let e := (d.componentBlockLegEquiv B).symm.trans (d.nativeComponentLegEquiv B)
  have hinc (p : Fin (2 * (2 * T.card + d.externalPairCount B))) :
      (e p).1 = vEquiv (externalInsertionVertexOfLeg p) := by
    apply Subtype.ext
    rw [hv]
    exact (congrArg (fun x => x.1.1)
      (d.nativeComponentLegEquiv_include B ((d.componentBlockLegEquiv B).symm p))).trans
        (d.vertexDiagramLegEquiv_vertex (d.componentDiagramLeg B p))
  let iso : (d.1.restrictComponent (d.nativeComponent_mem B)).vertexGraph ≃g
      (d.restrictComponent B).vertexGraph := by
    simp only [ExternalInsertionDiagram.vertexGraph, ExternalInsertionDiagram.restrictComponent,
      ExternalInsertionDiagram.ofData_pairing]
    exact (d.1.restrictComponent (d.nativeComponent_mem B)).pairing.vertexGraphTransportIso
      e.symm Sigma.fst externalInsertionVertexOfLeg vEquiv.symm (fun p => by
        apply vEquiv.injective
        rw [Equiv.apply_symm_apply, ← hinc, Equiv.apply_symm_apply])
  exact iso.preconnected_iff.mp (d.1.restrictComponent_isConnected (d.nativeComponent_mem B)).1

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
