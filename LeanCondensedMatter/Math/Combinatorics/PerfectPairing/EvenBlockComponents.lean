import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlocks
import Mathlib.Algebra.Order.Antidiag.Pi

set_option linter.style.header false

/-!
# Restriction and assembly in even-block vertex coordinates

General vertex diagrams supply the pairing and incidence graph. These coordinate
operations enumerate one-legged external vertices and uniform even-width internal
vertices, restrict each component, and reconstruct diagrams from connected blocks.
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

open Combinatorics

/-- Split a component into its external vertices and its ambient interaction slots. -/
private def componentVertexEquiv {External Vertex : Type} {S : Finset Vertex}
    (B : Finset (External ⊕ ↥S)) : ↥B ≃ ↥B.toLeft ⊕ ↥(rightSubtypeSector B) :=
  (Equiv.subtypeSum (p := fun v : External ⊕ ↥S => v ∈ B)).trans <|
    Equiv.sumCongr ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft.symm)
      ((Equiv.subtypeEquivRight fun v : ↥S => (mem_rightSubtypeSector_subtype B v).symm).trans
        (Equiv.subtypeSubtypeEquivSubtype fun hv => rightSubtypeSector_subset B hv))

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ} {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)

private theorem mem_component_iff_partner {L : Type*} {P : PairingOn L}
    {f : L → Fin (2 * E) ⊕ ↥S} (h : d.vertexGraph = P.vertexGraph f) (p : L) :
    f p ∈ B.1 ↔ f (P.val p) ∈ B.1 := by
  have hp := P.vertexGraph_reachable_partner f p
  rw [← h] at hp
  simp only [← d.vertexGraph.componentPartition.part_eq_iff_mem B.2,
    (d.vertexGraph.componentPartition_part_eq_iff_reachable _ _).2 hp.symm]

/-- Every connected component contains an even number of external insertions. -/
theorem externalSector_card_even :
    Even B.1.toLeft.card := by
  classical
  letI : Fintype (↥(↑B.1 : Set (Fin (2 * E) ⊕ ↥S))) := inferInstanceAs (Fintype ↥B.1)
  have h := d.even_sum_card (↑B.1) (d.mem_component_iff_partner B (P := d.2) (f := Sigma.fst) rfl)
  simp only [Fintype.card_fin] at h
  change Even (∑ v : ↥B.1, FiniteIndex.singletonBlockSize (2 * r) v.1) at h
  rw [← Equiv.sum_comp (componentVertexEquiv B.1).symm, Fintype.sum_sum_type] at h
  change Even ((∑ _ : ↥B.1.toLeft, 1) + ∑ _ : ↥(rightSubtypeSector B.1), 2 * r) at h
  simpa [Nat.even_add, Nat.even_mul] using h

/-- The local external-sector parameter: half the number of one-legged external insertions
carried by one connected component. -/
noncomputable abbrev externalPairCount : ℕ :=
  B.1.toLeft.halfCard (d.externalSector_card_even B)

/-- The canonical order-preserving shuffle of component-local external insertions into the
ambient external-insertion order. -/
noncomputable def componentExternalShuffle :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts => 2 * d.externalPairCount B)
      (2 * E) :=
  d.vertexGraph.componentPartition.shuffleOfFibers Sum.inl (fun _ => Finset.mem_univ _)
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
      ((Equiv.refl _).subtypeEquiv fun _ => Finset.mem_toLeft))
    (fun B => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono)

/-- Isolate one fiber of the same leg coordinates used to assemble independent blocks. -/
private noncomputable def componentBlockLegEquiv :
    Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B)) ≃
      {leg : Fin (2 * (r * S.card + E)) //
        (FiniteIndex.singletonBlockVertex (r := r)) leg ∈ B.1} := by
  let e := FiniteIndex.singletonBlockFamilyEquiv (r := r)
    d.componentExternalShuffle.slotEquiv.symm d.vertexGraph.componentPartition.rightSubtypeSectorEquiv
  refine ((e.subtypeEquiv ?_).trans (Equiv.sigmaSubtype B)).symm
  intro p
  cases p using FiniteIndex.singletonBlock_cases (r := r) (S := S) (E := E) <;>
    simp only [e, FiniteIndex.singletonBlockFamilyEquiv_singletonIndex,
      FiniteIndex.singletonBlockFamilyEquiv_blockIndex, FiniteIndex.singletonBlockVertex_singletonIndex,
      FiniteIndex.singletonBlockVertex_blockIndex] <;>
    exact (d.vertexGraph.componentPartition.part_eq_iff_mem B.2).symm.trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem componentBlockLegEquiv_singleton (e : Fin (2 * d.externalPairCount B)) :
    (d.componentBlockLegEquiv B (FiniteIndex.singletonIndex (r := r) _ _ e)).1 =
      FiniteIndex.singletonIndex (r := r) E S ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 := by
  have h := FiniteIndex.singletonBlockFamilyEquiv_singletonIndex (r := r)
    d.componentExternalShuffle.slotEquiv.symm d.vertexGraph.componentPartition.rightSubtypeSectorEquiv
    (d.componentExternalShuffle.slotEquiv ⟨B, e⟩)
  rw [Equiv.symm_apply_apply] at h
  exact (Equiv.symm_apply_eq _).2 h.symm

private theorem componentBlockLegEquiv_block (v : ↥(rightSubtypeSector B.1)) (l : Fin (2 * r)) :
    (d.componentBlockLegEquiv B (FiniteIndex.blockIndex (r := r) v l)).1 =
      FiniteIndex.blockIndex (r := r) (E := E) ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩ l := by
  let i := d.vertexGraph.componentPartition.rightSubtypeSectorEquiv
  have h := FiniteIndex.singletonBlockFamilyEquiv_blockIndex (r := r)
    d.componentExternalShuffle.slotEquiv.symm i (i.symm ⟨B, v⟩) l
  rw [Equiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq _).2 h.symm

/-- The component-local leg inclusions form a shuffle onto the ambient flattened legs. -/
noncomputable def componentLegShuffle :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))
      (2 * (r * S.card + E)) :=
  d.vertexGraph.componentPartition.shuffleOfFibers
    (FiniteIndex.singletonBlockVertex (r := r)) (fun _ => Finset.mem_univ _)
    d.componentBlockLegEquiv (fun B => FiniteIndex.singletonBlockMap_strictMono
      (rightSubtypeSector_subset B.1) _ _ (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono
      (d.componentBlockLegEquiv_singleton B) (d.componentBlockLegEquiv_block B))

/-- An external leg uses the increasing enumeration of the component's external sector. -/
@[simp]
theorem componentLegShuffle_singletonIndex
    (e : Fin (2 * d.externalPairCount B)) :
    d.componentLegShuffle.slotEquiv ⟨B,
        FiniteIndex.singletonIndex (r := r) (d.externalPairCount B) (rightSubtypeSector B.1) e⟩ =
      FiniteIndex.singletonIndex (r := r) E S ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 :=
  d.componentBlockLegEquiv_singleton B e

/-- An interaction leg retains its original interaction vertex and local leg index. -/
@[simp]
theorem componentLegShuffle_blockIndex
    (v : ↥(rightSubtypeSector B.1)) (l : Fin (2 * r)) :
    d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) (E := d.externalPairCount B) v l⟩ =
      FiniteIndex.blockIndex (r := r) (E := E)
        ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩ l :=
  d.componentBlockLegEquiv_block B v l

/-- Restrict one connected component to a standalone external-insertion diagram on its local
external and interaction sectors. -/
noncomputable def restrictComponent :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (d.externalPairCount B) N
      (rightSubtypeSector B.1) :=
  VertexDiagram.EvenBlocks.equivData.symm
    (((fun e => d.externalLabel ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1),
    (fun v => d.vertexLabel ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩)),
    d.pairing.restrictAlongEquiv _ (d.mem_component_iff_partner B d.vertexGraph_eq_ordered)
      (d.componentBlockLegEquiv B).symm)

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem componentLegShuffle_restrictComponent_partner
    (p : Fin (2 * (r * (rightSubtypeSector
      (B : Finset ((Fin (2 * E) ⊕ ↥S)))).card + d.externalPairCount B))) :
    d.componentLegShuffle.slotEquiv ⟨B, (d.restrictComponent B).pairing.val p⟩ =
      d.pairing.val (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
  change (d.componentBlockLegEquiv B _).1 = d.pairing.val (d.componentBlockLegEquiv B p).1
  simpa only [VertexDiagram.EvenBlocks.restrictComponent, pairing_equivData_symm, Equiv.symm_symm] using
    d.pairing.restrictAlongEquiv_partner_symm_val _ (d.mem_component_iff_partner B d.vertexGraph_eq_ordered)
      (d.componentBlockLegEquiv B).symm p

/-- A component remains connected in local coordinates, even for a pure vacuum block. -/
theorem restrictComponent_isConnected :
    (d.restrictComponent B).vertexGraph.Connected := by
  classical
  let T := rightSubtypeSector B.1
  let vEquiv : (Fin (2 * d.externalPairCount B) ⊕ ↥T) ≃ ↥B.1 :=
    (Equiv.sumCongr (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv
      (Equiv.refl _)).trans (componentVertexEquiv B.1).symm
  have hv (p : Fin (2 * (r * T.card + d.externalPairCount B))) :
      (vEquiv ((FiniteIndex.singletonBlockVertex (r := r)) p)).1 =
        (FiniteIndex.singletonBlockVertex (r := r)) (d.componentLegShuffle.slotEquiv ⟨B, p⟩) := by
    cases p using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := d.externalPairCount B) <;>
      dsimp only [T] <;> simp only [componentLegShuffle_singletonIndex, componentLegShuffle_blockIndex,
        FiniteIndex.singletonBlockVertex_singletonIndex, FiniteIndex.singletonBlockVertex_blockIndex] <;> rfl
  have iso : (d.restrictComponent B).vertexGraph ≃g
      d.vertexGraph.induce (↑B.1 : Set ((Fin (2 * E) ⊕ ↥S))) := by
    simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered,
      VertexDiagram.EvenBlocks.restrictComponent, pairing_equivData_symm]
    exact d.pairing.vertexGraphRestrictAlongEquivIso
      (s := (↑B.1 : Set ((Fin (2 * E) ⊕ ↥S)))) (FiniteIndex.singletonBlockVertex (r := r))
      (FiniteIndex.singletonBlockVertex (r := r)) (d.mem_component_iff_partner B d.vertexGraph_eq_ordered)
      (d.componentBlockLegEquiv B).symm vEquiv (fun p => (hv p).symm)
  obtain ⟨v, -, hvB⟩ := d.vertexGraph.componentPartition.part_surjOn B.2
  exact iso.connected_iff.mpr
    (hvB ▸ d.vertexGraph.connected_induce_componentPartition_part v)

/-- The total ordered inter-component inversion parity of the full component-leg shuffle is exactly
the parity of the external-only component shuffle. -/
theorem componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.componentLegShuffle.orderedBlockInversionCount blockOrder % 2 =
      d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 := by
  classical
  let e (B : d.vertexGraph.componentPartition.parts) :
      (Fin (2 * d.externalPairCount B) ⊕ (Σ _ : ↥(rightSubtypeSector B.1), Fin (2 * r))) ≃
        Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B)) :=
    (Equiv.sumCongr (Equiv.refl (Fin (2 * d.externalPairCount B)))
      (Equiv.sigmaEquivProd (↥(rightSubtypeSector B.1)) (Fin (2 * r)))).trans
      (FiniteIndex.singletonBlockEquiv (r := r) (d.externalPairCount B) (rightSubtypeSector B.1)).symm
  refine FamilySlotShuffleTo.orderedBlockInversionCount_modEq_of_dvd_card
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(rightSubtypeSector B.1)) (L := fun _ _ => Fin (2 * r))
    (n := 2) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => by simpa using even_two_mul r) ?_ ?_
  · intro B C _ p q
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonIndex (r := r) _ _ p⟩ ↔ _
    simp only [d.componentLegShuffle_singletonIndex, Fin.lt_def, FiniteIndex.singletonIndex_val]
    rfl
  · intro B C hBC v p t x
    obtain ⟨q | ⟨w, q⟩, rfl⟩ := (e C).surjective x
    · change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
        d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) v p⟩ ↔
        d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
        d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) v t⟩
      simp only [d.componentLegShuffle_singletonIndex, d.componentLegShuffle_blockIndex,
        FiniteIndex.singletonIndex_lt_blockIndex]
    change d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := r) w q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) v p⟩ ↔
      d.componentLegShuffle.slotEquiv ⟨C, FiniteIndex.blockIndex (r := r) w q⟩ <
      d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.blockIndex (r := r) v t⟩
    -- Distinct components cannot share an ambient vertex, so the local leg tie-break drops out.
    have hne : w.1 ≠ v.1 := by
      intro h
      let x : ↥S := ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩
      exact hBC (Subtype.ext (d.vertexGraph.componentPartition.eq_of_mem_parts B.2 C.2
        ((mem_rightSubtypeSector_subtype B.1 x).1 v.2)
        ((mem_rightSubtypeSector_subtype C.1 x).1 (h ▸ w.2))))
    simp only [d.componentLegShuffle_blockIndex, FiniteIndex.blockIndex_lt_iff,
      Subtype.mk.injEq, hne, false_and, or_false]

end Combinatorics.VertexDiagram.EvenBlocks

namespace Combinatorics

variable {r E N : ℕ}

/-- Canonical increasing external source slots, grouped by a partition into
independent even-sized blocks. -/
noncomputable def ComponentAssembly.sourceEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    Fin (2 * E) ≃
      Σ B : π.parts,
        Fin (2 * B.1.halfCard (heven B)) := by
  classical
  refine ((Equiv.subtypeUnivEquiv
    (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans
      π.equivSigmaParts).trans ?_
  exact Equiv.sigmaCongrRight fun B => (B.1.evenOrderIso (heven B)).symm.toEquiv

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
private noncomputable def ComponentAssembly.interactionEquiv
    {ι : Type*} {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥(S ∩ σ.blockSlotSet B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (fun v : ↥S => σ.owner v.1) (fun B => S ∩ σ.blockSlotSet B)
    (fun _ _ hv => (Finset.mem_inter.mp hv).1)
    (fun B v => by
      simp only [Finset.mem_inter, σ.mem_blockSlotSet, v.2, true_and])

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N)

/-- A **concrete** equivalence between the full flattened legs and the
disjoint union of each independently specified external block's flattened
legs. Both external-slot order and interaction-vertex identity are retained. -/
noncomputable def ComponentAssembly.legEquiv (S : Finset (Fin N)) :
    Fin (2 * (r * S.card + E)) ≃
      Σ B : π.parts,
        Fin (2 * (r * (S ∩ σ.blockSlotSet B).card +
          (B.1.halfCard (heven B)))) :=
  FiniteIndex.singletonBlockFamilyEquiv (r := r) (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
private noncomputable def ComponentAssembly.vertexEquiv (S : Finset (Fin N)) :
    (Fin (2 * E) ⊕ ↥S) ≃
      Σ B : π.parts,
        (Fin (2 * B.1.halfCard (heven B)) ⊕ ↥(S ∩ σ.blockSlotSet B)) :=
  FiniteIndex.singletonBlockFamilyVertexEquiv (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The first coordinate is the external block owner, independently of local order. -/
private theorem ComponentAssembly.vertexEquiv_fst (S : Finset (Fin N)) (v : (Fin (2 * E) ⊕ ↥S)) :
    (ComponentAssembly.vertexEquiv π heven σ S v).1 =
      π.extendPart (fun v : ↥S => σ.owner v.1) v := by
  cases v <;> rfl

/-- Every independent local Wick block embeds its **entire** flattened
fermion-leg sequence in strictly increasing ambient order. This is
stronger than preserving source insertion order alone: it preserves
the relative order of all interaction legs, including blocks without
interaction vertices. -/
theorem ComponentAssembly.blockLegEmbedding_strictMono (S : Finset (Fin N))
    (B : π.parts) :
    StrictMono (fun p : Fin (2 * (r * (S ∩ σ.blockSlotSet B).card +
        (B.1.halfCard (heven B)))) =>
      ((ComponentAssembly.legEquiv (r := r) π heven σ) S).symm ⟨B, p⟩) := by
  classical
  have hTS : S ∩ σ.blockSlotSet B ⊆ S := fun _ hv => (Finset.mem_inter.mp hv).1
  refine FiniteIndex.singletonBlockMap_strictMono (r := r) hTS
    (fun p => ((ComponentAssembly.legEquiv (r := r) π heven σ) S).symm ⟨B, p⟩)
    (fun e => (ComponentAssembly.sourceEquiv π heven).symm ⟨B, e⟩) ?_ ?_ ?_
  · exact fun _ _ h => (B.1.evenOrderIso (heven B)).strictMono h
  · intro e
    rw [Equiv.symm_apply_eq, ComponentAssembly.legEquiv,
      FiniteIndex.singletonBlockFamilyEquiv_singletonIndex, Equiv.apply_symm_apply]
  · intro v l
    have hv : ((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩ = ⟨v.1, hTS v.2⟩ :=
      Subtype.ext rfl
    rw [← hv, Equiv.symm_apply_eq, ComponentAssembly.legEquiv,
      FiniteIndex.singletonBlockFamilyEquiv_blockIndex, Equiv.apply_symm_apply]

section

variable {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.halfCard (heven B)) N (S ∩ σ.blockSlotSet B))

/-- Assemble the labelled diagrams using the disjoint union of their pairings
in the canonical leg coordinates. -/
noncomputable def ComponentAssembly.assembleDiagram :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  VertexDiagram.EvenBlocks.equivData.symm
    (((fun i => (F (ComponentAssembly.sourceEquiv π heven i).1).externalLabel
      (ComponentAssembly.sourceEquiv π heven i).2),
    (fun v => (F (ComponentAssembly.interactionEquiv σ S v).1).vertexLabel
      (ComponentAssembly.interactionEquiv σ S v).2)),
    (PairingOn.sigmaFiberEquiv (ComponentAssembly.legEquiv (r := r) π heven σ S)
      (fun B => (F B).pairing)).1)

@[simp]
theorem ComponentAssembly.assembleDiagram_pairing :
    (ComponentAssembly.assembleDiagram π heven σ S F).pairing =
      (PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
        (ComponentAssembly.legEquiv (r := r) π heven σ S) :=
  VertexDiagram.EvenBlocks.pairing_equivData_symm _

/-- Connected local pairings recover the prescribed full vertex partition.
The graph argument uses the general pairing-fiber embedding directly. -/
theorem ComponentAssembly.componentPartition_assembleDiagram
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      Finpartition.fibers (π.extendPart (fun v : ↥S => σ.owner v.1)) := by
  simp only [SimpleGraph.componentPartition, Finpartition.fibers_eq_iff, SimpleGraph.ConnectedComponent.eq]
  simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered] at hconnected ⊢
  rw [ComponentAssembly.assembleDiagram_pairing]
  simpa only [ComponentAssembly.vertexEquiv_fst] using
    PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff
      (fun B => (F B).pairing) (ComponentAssembly.legEquiv (r := r) π heven σ S)
      (ComponentAssembly.vertexEquiv π heven σ S)
      (FiniteIndex.singletonBlockVertex (r := r)) (fun _ => (FiniteIndex.singletonBlockVertex (r := r)))
      (FiniteIndex.singletonBlockFamilyVertexEquiv_vertex
        (ComponentAssembly.sourceEquiv π heven) (ComponentAssembly.interactionEquiv σ S)) hconnected

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_externalLabel
    (B : π.parts)
    (i : Fin (2 * B.1.halfCard (heven B))) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).externalLabel
        ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i :=
  congrArg (fun p : Σ B : π.parts, Fin (2 * B.1.halfCard (heven B)) => (F p.1).externalLabel p.2)
    ((ComponentAssembly.sourceEquiv π heven).apply_symm_apply ⟨B, i⟩)

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_vertexLabel
    (B : π.parts) (v : ↥(S ∩ σ.blockSlotSet B)) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).vertexLabel
        (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v :=
  congrArg (fun p : Σ B : π.parts, ↥(S ∩ σ.blockSlotSet B) => (F p.1).vertexLabel p.2)
    ((ComponentAssembly.interactionEquiv σ S).apply_symm_apply ⟨B, v⟩)

end

/-- Independent block assembly retains labels and pairing partners. -/
private theorem ComponentAssembly.assembleDiagram_injective
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N)) :
    Function.Injective (ComponentAssembly.assembleDiagram (r := r) (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) π heven σ S) := by
  intro F G h
  funext B
  apply VertexDiagram.EvenBlocks.ext
  · funext e
    simpa only [(ComponentAssembly.assembleDiagram_externalLabel π heven σ)] using
      congrArg (fun d => d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, e⟩)) h
  · funext v
    simpa only [(ComponentAssembly.assembleDiagram_vertexLabel π heven σ)] using
      congrArg (fun d => d.vertexLabel (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩)) h
  · have hp := congrArg VertexDiagram.EvenBlocks.pairing h
    simp only [ComponentAssembly.assembleDiagram_pairing] at hp
    exact congrFun ((PairingOn.sigmaFiberEquiv (ComponentAssembly.legEquiv (r := r) π heven σ S)).injective
      (a₁ := fun C => (F C).pairing) (a₂ := fun C => (G C).pairing) (Subtype.ext hp)) B

section

variable {ExternalLabel InternalLabel M : Type*}
    (w : ∀ A : Finset (Fin (2 * E)), ∀ h : Even A.card, ∀ T : Finset (Fin N),
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) N T → M)

private theorem ComponentAssembly.weight_congr
    {A A' : Finset (Fin (2 * E))} {T T' : Finset (Fin N)}
    (h : Even A.card) (h' : Even A'.card)
    (x : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) N T)
    (y : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A'.halfCard h') N T')
    (ha : A = A') (ht : T = T')
    (he : ∀ i, x.externalLabel ((finCongr (congrArg (2 * ·) (Finset.halfCard_congr h h' ha))).symm i) =
      y.externalLabel i)
    (hv : ∀ v : ↥T', x.vertexLabel ⟨v.1, ht.symm ▸ v.2⟩ = y.vertexLabel v)
    (hp : x.pairing.transport (finCongr (congrArg (2 * ·)
      (show r * T.card + A.halfCard h = r * T'.card + A'.halfCard h' by
        rw [ht, Finset.halfCard_congr h h' ha]))).symm = y.pairing) :
    w A h T x = w A' h' T' y := by
  subst A' T'
  have hxy : x = y := VertexDiagram.EvenBlocks.ext (funext he) (funext hv) hp
  rw [hxy]

/-- Restricting an assembled diagram to the component over an external block recovers
the labelled local diagram in standard slot order. Any evaluation depending on the
external sector and the standardized diagram is preserved, including for empty slots. -/
theorem ComponentAssembly.restrictComponent_assembleDiagram
    (eval : ∀ A : Finset (Fin (2 * E)), ∀ h : Even A.card, ∀ m : ℕ,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) m Finset.univ → M)
    (S : Finset (Fin N))
    (F : ∀ B : π.parts, VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
      (B.1.halfCard (heven B)) N (S ∩ σ.blockSlotSet B))
    (hpart : (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      Finpartition.fibers (π.extendPart (fun v : ↥S => σ.owner v.1)))
    (C : (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition.parts)
    (B : π.parts) (hB : C.1.toLeft = B.1)
    {m : ℕ} (hm : (S ∩ σ.blockSlotSet B).card = m) :
    let d := ComponentAssembly.assembleDiagram π heven σ S F
    eval C.1.toLeft (d.externalSector_card_even C) (rightSubtypeSector C.1).card
        (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv _ rfl) (d.restrictComponent C)) =
      eval B.1 (heven B) m (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv _ hm) (F B)) := by
  classical
  subst m
  let d := ComponentAssembly.assembleDiagram π heven σ S F
  have hsector : rightSubtypeSector C.1 = S ∩ σ.blockSlotSet B := by
    rw [rightSubtypeSector_eq_filter C.1 (fun v => σ.owner v = B)
      (fun v => π.mem_iff_extendPart _ d.vertexGraph.componentPartition hpart C B hB (.inr v))]
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, σ.mem_blockSlotSet]
  refine ComponentAssembly.weight_congr
    (fun A h T x => eval A h T.card (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv T rfl) x))
    (d.externalSector_card_even C) (heven B)
    (d.restrictComponent C) (F B) hB hsector ?_ ?_ ?_
  · intro i
    exact (Finset.restrictEvenOrder_eq_of_eq d.externalLabel (d.externalSector_card_even C)
      (heven B) hB i).trans (ComponentAssembly.assembleDiagram_externalLabel π heven σ S F B i)
  · exact ComponentAssembly.assembleDiagram_vertexLabel π heven σ S F B
  have hcards : r * (rightSubtypeSector C.1).card + d.externalPairCount C =
      r * (S ∩ σ.blockSlotSet B).card + B.1.halfCard (heven B) := by
    rw [hsector, VertexDiagram.EvenBlocks.externalPairCount,
      Finset.halfCard_congr (d.externalSector_card_even C) (heven B) hB]
  let k := finCongr (congrArg (fun k : ℕ => 2 * k) hcards)
  have hm : StrictMono (fun i => d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩) :=
    (d.componentLegShuffle.strictMono C).comp (fun _ _ hij => hij)
  have hleg (i : Fin (2 * (r * (S ∩ σ.blockSlotSet B).card + B.1.halfCard (heven B)))) :
      d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩ =
        (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, i⟩ := by
    apply congrFun (d.componentLegShuffle.slotEquiv_eq_of_strictMono_of_owner C
      (congrArg (fun k : ℕ => 2 * k) hcards) _
      (ComponentAssembly.blockLegEmbedding_strictMono π heven σ S B) ?_) i
    intro j
    let l := (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, j⟩
    have hl : (FiniteIndex.singletonBlockVertex (r := r)) l ∈ C.1 := by
      rw [π.mem_iff_extendPart _ d.vertexGraph.componentPartition hpart C B hB,
        ← ComponentAssembly.vertexEquiv_fst π heven σ]
      simp only [l, ComponentAssembly.vertexEquiv, ComponentAssembly.legEquiv,
        FiniteIndex.singletonBlockFamilyVertexEquiv_vertex, Equiv.apply_symm_apply]
    exact Subtype.ext ((d.vertexGraph.componentPartition.part_eq_iff_mem C.2).2 hl)
  refine Subtype.ext (Equiv.ext fun i => ?_)
  apply hm.injective
  dsimp only
  rw [PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply,
    d.componentLegShuffle_restrictComponent_partner, hleg, hleg]
  simp only [d, ComponentAssembly.assembleDiagram_pairing]
  rw [PairingOn.sigmaCongrRight_transport_partner]

end

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block contains an external vertex, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ComponentAssembly.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*} :=
  ∀ B : π.parts,
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.halfCard (heven B)) N
        ((Finset.univ : Finset (Fin N)) ∩ σ.blockSlotSet B) //
      d.vertexGraph.Connected}

/-- Replace the slots assigned to each block by their increasing ranks. Only
the number of slots remains in the type of the connected local diagram. -/
noncomputable def ComponentAssembly.standardizeBlocks {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) π heven σ ≃
    (∀ B : π.parts, {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
      (B.1.halfCard (heven B)) (size B) Finset.univ // d.vertexGraph.Connected}) :=
  Equiv.piCongrRight fun B =>
    let e := standardSlotEquiv ((Finset.univ : Finset (Fin N)) ∩ σ.blockSlotSet B)
      (m := size B) (by simp)
    Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).connected_iff)

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
private noncomputable def ComponentAssembly.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π heven σ ≃
      {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition =
          Finpartition.fibers (π.extendPart
            (fun v : ↥(Finset.univ : Finset (Fin N)) => σ.owner v.1))} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ComponentAssembly.assembleDiagram π heven σ S (fun B => (F B).1),
      ComponentAssembly.componentPartition_assembleDiagram π heven σ S (fun B => (F B).1) (fun B => (F B).2.preconnected)⟩) ?_
  constructor
  · intro F G h
    funext B
    apply Subtype.ext
    exact congrFun (ComponentAssembly.assembleDiagram_injective π heven σ S
      (a₁ := fun B => (F B).1) (a₂ := fun B => (G B).1) (congrArg Subtype.val h)) B
  · rintro ⟨d, hlayout⟩
    let e := ComponentAssembly.legEquiv (r := r) π heven σ S
    have hreach : ∀ a b, d.vertexGraph.Reachable a b ↔
        (ComponentAssembly.vertexEquiv π heven σ S a).1 =
          (ComponentAssembly.vertexEquiv π heven σ S b).1 := by
      simpa only [ComponentAssembly.vertexEquiv_fst, SimpleGraph.componentPartition,
        Finpartition.fibers_eq_iff, SimpleGraph.ConnectedComponent.eq] using hlayout
    have hP (p) : (e (d.pairing.val p)).1 = (e p).1 := by
      have hp := d.pairing.vertexGraph_reachable_partner (FiniteIndex.singletonBlockVertex (r := r)) p
      rw [← d.vertexGraph_eq_ordered] at hp
      simpa only [ComponentAssembly.vertexEquiv, e, ComponentAssembly.legEquiv,
        FiniteIndex.singletonBlockFamilyVertexEquiv_vertex] using (hreach _ _).1 hp
    let P := (PairingOn.sigmaFiberEquiv e).symm ⟨d.pairing, hP⟩
    let F (B : π.parts) :
        VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (B.1.halfCard (heven B)) N
          (S ∩ σ.blockSlotSet B) :=
      VertexDiagram.EvenBlocks.equivData.symm
        (((fun i => d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)),
        (fun v => d.vertexLabel ((ComponentAssembly.interactionEquiv σ S).symm ⟨B, v⟩))),
        P B)
    have hRound : (ComponentAssembly.assembleDiagram π heven σ) S F = d := by
      apply VertexDiagram.EvenBlocks.ext
      · funext i
        exact congrArg d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ComponentAssembly.interactionEquiv σ) S).symm_apply_apply v)
      · simp only [ComponentAssembly.assembleDiagram_pairing, F, VertexDiagram.EvenBlocks.pairing_equivData_symm]
        exact congrArg Subtype.val ((PairingOn.sigmaFiberEquiv e).apply_symm_apply ⟨d.pairing, hP⟩)
    refine ⟨fun B => ⟨F B, ?_⟩, Subtype.ext hRound⟩
    obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts B.2
    letI : Nonempty (Fin (2 * B.1.halfCard (heven B))) :=
      ⟨(B.1.evenOrderIso (heven B)).symm ⟨v, hv⟩⟩
    refine ⟨?_⟩
    rw [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered]
    apply PairingOn.vertexGraph_sigmaCongrRight_transport_preconnected
      (fun C => (F C).pairing) e (ComponentAssembly.vertexEquiv π heven σ S)
      (FiniteIndex.singletonBlockVertex (r := r)) (fun _ => (FiniteIndex.singletonBlockVertex (r := r)))
      (FiniteIndex.singletonBlockFamilyVertexEquiv_vertex
        (ComponentAssembly.sourceEquiv π heven) (ComponentAssembly.interactionEquiv σ S)) ?_ B
    intro u v huv
    simpa only [← hRound, VertexDiagram.EvenBlocks.vertexGraph_eq_ordered,
      ComponentAssembly.assembleDiagram_pairing] using (hreach u v).2 huv

end

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one connected local labelled
diagram on standard slots for each block. This includes empty interaction fibers. -/
noncomputable def ComponentAssembly.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)} //
      d.1.vertexGraph.componentPartitionAlong Sum.inl = π} ≃
      Σ size : ↥((Finset.univ : Finset π.parts).piAntidiag N),
        FamilySlotShuffleTo size.1 N ×
          (∀ B : π.parts, {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
            (B.1.halfCard (heven B)) (size.1 B) Finset.univ // d.vertexGraph.Connected}) := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
    Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)}
  let P := {d : V // d.1.vertexGraph.componentPartitionAlong Sum.inl = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (Finpartition.fiberPartsEquivAlong d.1.1.vertexGraph.connectedComponentMk Sum.inl (fun {_} _ => d.1.2 _)).trans
      (Equiv.subtypeEquivRight (fun _ => by
        rw [show Finpartition.fibers (d.1.1.vertexGraph.connectedComponentMk ∘ Sum.inl) = π from d.2]))
  let zOf (d : P) := e fun i => reindex d
    (d.1.1.vertexGraph.connectedComponentMk (.inr ⟨i, Finset.mem_univ i⟩)).toPart
  let layout (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N)
      (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :=
    d.vertexGraph.componentPartition = Finpartition.fibers (π.extendPart (fun v : ↥S => z.2.owner v.1))
  have layout_iff (z) (d : P) : zOf d = z ↔ layout z d.1.1 := by
    unfold zOf layout
    rw [← e.eq_symm_apply, funext_iff]
    refine Iff.trans ?_ (π.fibers_eq_extendPart_iff (fun v : ↥S => z.2.owner v.1)
      d.1.1.vertexGraph.connectedComponentMk).symm
    have project (v : ↥S) :
        (reindex d (d.1.1.vertexGraph.connectedComponentMk (.inr v)).toPart).val =
          (d.1.1.vertexGraph.componentPartition.part (.inr v)).toLeft :=
      Finpartition.fiberPartsEquivAlong_inl d.1.1.vertexGraph.connectedComponentMk (fun {_} _ => d.1.2 _)
        (d.1.1.vertexGraph.connectedComponentMk (.inr v)).toPart
    exact ⟨fun h => ⟨d.2, fun v => (project v).symm.trans (congrArg Subtype.val (h v.1))⟩,
      fun h i => Subtype.ext ((project ⟨i, Finset.mem_univ i⟩).trans (h.2 _))⟩
  let fiberEquiv (z) : {d : P // zOf d = z} ≃ Subtype (layout z) :=
    (Equiv.subtypeEquivRight (layout_iff z)).trans <|
      (Equiv.subtypeSubtypeEquivSubtype (q := fun d : V => layout z d.1)
        (fun {d} h => ((π.fibers_eq_extendPart_iff _ d.1.vertexGraph.connectedComponentMk).mp h).1)).trans <|
      Equiv.subtypeSubtypeEquivSubtype
        (fun {_} => surjective_componentMk_inl_of_extendPart π _ _)
  refine (Equiv.sigmaFiberEquiv zOf).symm.trans ((Equiv.sigmaCongrRight fun z =>
    (fiberEquiv z).trans ((ComponentAssembly.connectedBlockFamilyEquivFiber
      (r := r) (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm.trans
        (ComponentAssembly.standardizeBlocks π heven z.2))).trans ?_)
  exact
    { toFun := fun z =>
        ⟨⟨z.1.1, Finset.mem_piAntidiag.mpr
          ⟨FamilySlotShuffleTo.nonempty_iff_sum.mp ⟨z.1.2⟩, fun _ _ => Finset.mem_univ _⟩⟩,
          z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2.1⟩, z.2.2⟩
      left_inv := by rintro ⟨⟨s, τ⟩, F⟩; rfl
      right_inv := by rintro ⟨⟨s, hs⟩, τ, F⟩; rfl }

end Combinatorics
