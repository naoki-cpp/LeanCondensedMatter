import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.EvenBlockRestriction
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle

set_option linter.style.header false

/-!
# Assembly of external components

An even partition of the external sources and a choice of interaction owners
determine the component layout. Only the physical leg coordinates require
evenness. Independent connected blocks assemble exactly the diagrams of the
prescribed vertex partition, with labels, leg order, and partners preserved.
No times, weights, or statistics enter the assembly.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

section Assignment

variable {External Internal : Type*} [Fintype External] [Fintype Internal]
  [DecidableEq External] [DecidableEq Internal]

variable (π : Finpartition (Finset.univ : Finset External)) (owner : Internal → π.parts)

/-- Extend each external vertex's block label by the assigned internal labels. -/
noncomputable def externalBlockOwner : External ⊕ Internal → π.parts :=
  Sum.elim (fun e => ⟨π.part e, π.part_mem.2 (Finset.mem_univ e)⟩) owner

/-- An assignment recovers the full component partition exactly when it matches the
external partition and the external support of each internal vertex. In particular,
each assigned block is nonempty, so no vacuum component can be hidden by projection. -/
theorem componentPartition_eq_externalBlockOwner_fibers_iff (G : SimpleGraph (External ⊕ Internal)) :
    G.componentPartition = Finpartition.fibers (externalBlockOwner π owner) ↔
      G.componentPartitionAlong Sum.inl = π ∧
      ∀ v, (G.componentBlock (.inr v)).toLeft = (owner v).1 := by
  constructor
  · intro h
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      ext e
      rw [Finset.mem_toLeft, SimpleGraph.componentBlock, h, Finpartition.mem_fibers_part,
        eq_comm, Subtype.ext_iff]
      exact π.part_eq_iff_mem (externalBlockOwner π owner v).2
    refine ⟨Finpartition.eq_of_part_eq_on _ _ fun e _ => ?_, fun v => proj (.inr v)⟩
    rw [componentPartitionAlong_inl_part, proj]
    rfl
  · rintro ⟨hext, hint⟩
    have proj (v : External ⊕ Internal) :
        (G.componentBlock v).toLeft = (externalBlockOwner π owner v).1 := by
      cases v with
      | inl e => rw [← componentPartitionAlong_inl_part, hext]; rfl
      | inr i => exact hint i
    refine Finpartition.eq_of_part_eq_on _ _ fun v _ => ?_
    ext w
    rw [Finpartition.mem_fibers_part, Subtype.ext_iff, ← proj v, ← proj w]
    change w ∈ G.componentBlock v ↔ _
    rw [← G.componentBlock_eq_iff_mem (G.componentBlock_mem_componentPartition v), eq_comm]
    refine ⟨congrArg Finset.toLeft, fun h => ?_⟩
    have hn := π.ne_bot (externalBlockOwner π owner v).2
    rw [← proj v] at hn
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact G.componentPartition.eq_of_mem_parts (G.componentBlock_mem_componentPartition v)
      (G.componentBlock_mem_componentPartition w) (Finset.mem_toLeft.mp he)
      (Finset.mem_toLeft.mp (h ▸ he))

/-- A component assignment cannot leave any internal vertex in a vacuum component. -/
theorem hasNoVacuumComponent_of_externalBlockOwner_fibers
    (G : SimpleGraph (External ⊕ Internal)) (h : G.componentPartition = Finpartition.fibers (externalBlockOwner π owner)) :
    HasNoVacuumComponent G := by
  apply (hasNoVacuumComponent_iff_reachable_internal G).2
  intro v
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot (owner v).2)
  refine ⟨e, (G.mem_componentBlock _ _).1 (Finset.mem_toLeft.mp ?_)⟩
  rw [((componentPartition_eq_externalBlockOwner_fibers_iff π owner G).mp h).2]
  exact he

end Assignment

variable {r E N : ℕ}

/-- The interaction vertices assigned to a particular external block. -/
def ComponentAssembly.interactionBlock
    {ι : Type*} [DecidableEq ι] {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (B : ι) : Finset (Fin N) :=
  S.filter (fun v => (σ.slotEquiv.symm v).1 = B)

/-- Each retained interaction slot has the owner specified by the ambient shuffle. -/
def ComponentAssembly.interactionOwner
    {ι : Type*} {size : ι → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (v : ↥S) : ι := (σ.slotEquiv.symm v.1).1

/-- Canonical increasing external source slots, grouped by a partition into
independent even-sized blocks. -/
noncomputable def ComponentAssembly.sourceEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    Fin (2 * E) ≃
      Σ B : π.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) := by
  classical
  refine ((Equiv.subtypeUnivEquiv
    (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans
      π.equivSigmaParts).trans ?_
  exact Equiv.sigmaCongrRight fun B => (B.1.evenOrderIso (heven B)).symm.toEquiv

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
private noncomputable def ComponentAssembly.interactionEquiv
    {ι : Type*} [DecidableEq ι] {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥((ComponentAssembly.interactionBlock σ) S B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (ComponentAssembly.interactionOwner σ S) (ComponentAssembly.interactionBlock σ S)
    (fun _ _ hv => (Finset.mem_filter.mp hv).1)
    (fun B v => by
      simp only [ComponentAssembly.interactionBlock, ComponentAssembly.interactionOwner,
        Finset.mem_filter, v.2, true_and])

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
        Fin (2 * (r * ((ComponentAssembly.interactionBlock σ) S B).card +
          ((B : Finset (Fin (2 * E))).card / 2))) :=
  FiniteIndex.singletonBlockFamilyEquiv (r := r) (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
private noncomputable def ComponentAssembly.vertexEquiv (S : Finset (Fin N)) :
    (Fin (2 * E) ⊕ ↥S) ≃
      Σ B : π.parts,
        (Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) ⊕ ↥((ComponentAssembly.interactionBlock σ) S B)) :=
  FiniteIndex.singletonBlockFamilyVertexEquiv (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The first coordinate is the external block owner, independently of local order. -/
private theorem ComponentAssembly.vertexEquiv_fst (S : Finset (Fin N)) (v : (Fin (2 * E) ⊕ ↥S)) :
    (ComponentAssembly.vertexEquiv π heven σ S v).1 =
      externalBlockOwner π (ComponentAssembly.interactionOwner σ S) v := by
  cases v <;> rfl

/-- Every independent local Wick block embeds its **entire** flattened
fermion-leg sequence in strictly increasing ambient order. This is
stronger than preserving source insertion order alone: it preserves
the relative order of all interaction legs, including blocks without
interaction vertices. -/
theorem ComponentAssembly.blockLegEmbedding_strictMono (S : Finset (Fin N))
    (B : π.parts) :
    StrictMono (fun p : Fin (2 * (r * ((ComponentAssembly.interactionBlock σ) S B).card +
        ((B : Finset (Fin (2 * E))).card / 2))) =>
      ((ComponentAssembly.legEquiv (r := r) π heven σ) S).symm ⟨B, p⟩) := by
  classical
  have hTS : ComponentAssembly.interactionBlock σ S B ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).1
  refine FiniteIndex.singletonBlockMap_strictMono (r := r) hTS
    (fun p => ((ComponentAssembly.legEquiv (r := r) π heven σ) S).symm ⟨B, p⟩)
    (fun e => (ComponentAssembly.sourceEquiv π heven).symm ⟨B, e⟩) ?_ ?_ ?_
  · exact fun _ _ h => (B.1.evenOrderIso (heven B)).strictMono h
  · intro e
    apply (ComponentAssembly.legEquiv (r := r) π heven σ S).injective
    rw [Equiv.apply_symm_apply, ComponentAssembly.legEquiv,
      FiniteIndex.singletonBlockFamilyEquiv_singletonIndex, Equiv.apply_symm_apply]
  · intro v l
    have hv : ((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩ = ⟨v.1, hTS v.2⟩ :=
      Subtype.ext rfl
    rw [← hv]
    apply (ComponentAssembly.legEquiv (r := r) π heven σ S).injective
    rw [Equiv.apply_symm_apply, ComponentAssembly.legEquiv,
      FiniteIndex.singletonBlockFamilyEquiv_blockIndex, Equiv.apply_symm_apply]

/-- A leg and its incident vertex have exactly the same independent
external-block owner. More strongly, the vertex inside that block is
preserved by the two canonical equivalences. -/
private theorem ComponentAssembly.vertexEquiv_vertexOfLeg (S : Finset (Fin N))
    (leg : Fin (2 * (r * S.card + E))) :
    (ComponentAssembly.vertexEquiv π heven σ) S ((FiniteIndex.singletonBlockVertex (r := r)) leg) =
      ⟨((ComponentAssembly.legEquiv (r := r) π heven σ) S leg).1,
        (FiniteIndex.singletonBlockVertex (r := r)) ((ComponentAssembly.legEquiv (r := r) π heven σ) S leg).2⟩ :=
  FiniteIndex.singletonBlockFamilyVertexEquiv_vertex
    (ComponentAssembly.sourceEquiv π heven) (ComponentAssembly.interactionEquiv σ S) leg

/-- Assemble the labelled diagrams using the disjoint union of their pairings
in the canonical leg coordinates. -/
noncomputable def ComponentAssembly.assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.card / 2) N (ComponentAssembly.interactionBlock σ S B)) :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  VertexDiagram.EvenBlocks.ofData
    (fun i => (F (ComponentAssembly.sourceEquiv π heven i).1).externalLabel
      (ComponentAssembly.sourceEquiv π heven i).2)
    (fun v => (F (ComponentAssembly.interactionEquiv σ S v).1).vertexLabel
      (ComponentAssembly.interactionEquiv σ S v).2)
    ((PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
      (ComponentAssembly.legEquiv (r := r) π heven σ S))

@[simp]
theorem ComponentAssembly.assembleDiagram_pairing
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.card / 2) N (ComponentAssembly.interactionBlock σ S B)) :
    (ComponentAssembly.assembleDiagram π heven σ S F).pairing =
      (PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
        (ComponentAssembly.legEquiv (r := r) π heven σ S) :=
  VertexDiagram.EvenBlocks.ofData_pairing _ _ _

/-- The prescribed layout identifies precisely those vertices whose block indices agree. -/
private theorem ComponentAssembly.layout_iff_reachable (S : Finset (Fin N))
    (G : SimpleGraph (Fin (2 * E) ⊕ ↥S)) :
    G.componentPartition = Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ S)) ↔
      ∀ a b, G.Reachable a b ↔ (ComponentAssembly.vertexEquiv π heven σ S a).1 =
        (ComponentAssembly.vertexEquiv π heven σ S b).1 := by
  simp only [ComponentAssembly.vertexEquiv_fst]
  exact G.componentPartition_eq_fibers_iff _

/-- Connected local pairings recover the prescribed full vertex partition.
The graph argument uses the general pairing-fiber embedding directly. -/
theorem ComponentAssembly.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.card / 2) N (ComponentAssembly.interactionBlock σ S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ S)) := by
  apply (ComponentAssembly.layout_iff_reachable π heven σ S _).2
  simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered] at hconnected ⊢
  rw [ComponentAssembly.assembleDiagram_pairing]
  exact PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff _ _ _ _ _
    (ComponentAssembly.vertexEquiv_vertexOfLeg π heven σ S) hconnected

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_externalLabel
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ComponentAssembly.interactionBlock σ) S B))
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).externalLabel
        ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i :=
  congrArg (fun p : Σ B : π.parts, Fin (2 * (B.1.card / 2)) => (F p.1).externalLabel p.2)
    ((ComponentAssembly.sourceEquiv π heven).apply_symm_apply ⟨B, i⟩)

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_vertexLabel
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ComponentAssembly.interactionBlock σ) S B))
    (B : π.parts) (v : ↥((ComponentAssembly.interactionBlock σ) S B)) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).vertexLabel
        (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v :=
  congrArg (fun p : Σ B : π.parts, ↥(ComponentAssembly.interactionBlock σ S B) => (F p.1).vertexLabel p.2)
    ((ComponentAssembly.interactionEquiv σ S).apply_symm_apply ⟨B, v⟩)


/-- An assigned component is exactly the fiber of its external block. -/
private theorem ComponentAssembly.mem_component_iff_vertexOwner
    (S : Finset (Fin N)) (G : SimpleGraph ((Fin (2 * E) ⊕ ↥S)))
    (hpart : G.componentPartition = Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ S)))
    (C : G.componentPartition.parts) (B : π.parts) (hB : C.1.toLeft = B.1)
    (v : (Fin (2 * E) ⊕ ↥S)) :
    v ∈ C.1 ↔ externalBlockOwner π (ComponentAssembly.interactionOwner σ S) v = B := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot B.2)
  have hCe : Sum.inl e ∈ C.1 := Finset.mem_toLeft.mp (hB.symm ▸ he)
  have howner : externalBlockOwner π (ComponentAssembly.interactionOwner σ S) (.inl e) = B :=
    Subtype.ext ((π.part_eq_iff_mem B.2).2 he)
  rw [← G.componentPartition.part_eq_of_mem C.2 hCe, hpart, Finpartition.mem_fibers_part,
    howner, eq_comm]

/-- The interaction sector is the fiber assigned to the component's external block. -/
theorem ComponentAssembly.componentInteractionSector_eq
    (S : Finset (Fin N)) (G : SimpleGraph ((Fin (2 * E) ⊕ ↥S)))
    (hpart : G.componentPartition = Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ S)))
    (C : G.componentPartition.parts) (B : π.parts) (hB : C.1.toLeft = B.1) :
    interactionSector C.1 = ComponentAssembly.interactionBlock σ S B :=
  interactionSector_eq_filter C.1 (fun v => (σ.slotEquiv.symm v).1 = B) fun v =>
    ComponentAssembly.mem_component_iff_vertexOwner π σ S G hpart C B hB (.inr v)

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
    exact congrFun (PairingOn.sigmaCongrRight_injective
      ((PairingOn.transportEquiv (ComponentAssembly.legEquiv (r := r) π heven σ S)).injective hp)) B

/-- The assembled diagram has prescribed external field labels exactly
when every local block carries the induced increasing-order restriction
of those labels. No relative ordering of the numerical times is used. -/
theorem ComponentAssembly.assembleDiagram_externalLabel_eq_iff
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ComponentAssembly.interactionBlock σ) S B))
    (labels : Fin (2 * E) → ExternalLabel) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).externalLabel = labels ↔
      ∀ B : π.parts,
        (F B).externalLabel =
          Finset.restrictEvenOrder labels B.1 (heven B) := by
  change _ ↔ ∀ B : π.parts, (F B).externalLabel =
    fun i => labels ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)
  rw [funext_iff, (ComponentAssembly.sourceEquiv π heven).forall_congr_left, Sigma.forall]
  simp only [ComponentAssembly.assembleDiagram_externalLabel, funext_iff]

/-- The component pairing agrees with the local pairing in canonical block coordinates. -/
theorem ComponentAssembly.restrictComponent_pairing_transport_eq
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition =
      Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ S)))
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1)
    (P : Pairing (r * ((ComponentAssembly.interactionBlock σ) S B).card + B.1.card / 2))
    (hcards : r * (interactionSector C.1).card + d.externalPairCount C =
      r * ((ComponentAssembly.interactionBlock σ) S B).card + B.1.card / 2)
    (hpartner : ∀ i, d.pairing.partner ((ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, i⟩) =
      (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, P.partner i⟩) :
    (d.restrictComponent C).pairing.transport
      (finCongr (congrArg (fun k : ℕ => 2 * k) hcards)).symm = P := by
  classical
  let k := finCongr (congrArg (fun k : ℕ => 2 * k) hcards)
  have hm : StrictMono (fun i => d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩) :=
    (d.componentLegShuffle.strictMono C).comp (fun _ _ hij => hij)
  have hleg (i : Fin (2 * (r * (ComponentAssembly.interactionBlock σ S B).card + B.1.card / 2))) :
      d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩ =
        (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, i⟩ := by
    have hmem (i : Fin (2 * (r * S.card + E))) :
        (FiniteIndex.singletonBlockVertex (r := r)) i ∈ C.1 ↔ ((ComponentAssembly.legEquiv (r := r) π heven σ) S i).1 = B := by
      rw [ComponentAssembly.mem_component_iff_vertexOwner π σ S d.vertexGraph hpart C B hB,
        ← ComponentAssembly.vertexEquiv_fst π heven σ, ComponentAssembly.vertexEquiv_vertexOfLeg]
    apply congrFun (StrictMono.eq_of_fin_range_subset hm
      (ComponentAssembly.blockLegEmbedding_strictMono π heven σ S B) ?_) i
    intro j
    let l := (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, j⟩
    have hl : (FiniteIndex.singletonBlockVertex (r := r)) l ∈ C.1 := (hmem l).2 (by
      dsimp only [l]
      rw [Equiv.apply_symm_apply])
    have ho : (d.componentLegShuffle.slotEquiv.symm l).1 = C :=
      Subtype.ext ((d.vertexGraph.componentBlock_eq_iff_mem C.2 _).2 hl)
    let y := (d.componentLegShuffle.ownerFiberEquiv C).symm_apply_apply ⟨l, ho⟩
    exact ⟨k _, (congrArg Subtype.val y : _ = l)⟩
  refine PairingOn.ext (Equiv.ext fun i => ?_)
  apply hm.injective
  dsimp only
  rw [PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply,
    d.componentLegShuffle_restrictComponent_partner, hleg, hleg]
  exact hpartner i

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block is required to be preconnected, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ComponentAssembly.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*} :=
  ∀ B : π.parts,
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        ((ComponentAssembly.interactionBlock σ) (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
private noncomputable def ComponentAssembly.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π σ ≃
      {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition =
          Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner σ Finset.univ))} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ComponentAssembly.assembleDiagram π heven σ S (fun B => (F B).1),
      ComponentAssembly.componentPartition_assembleDiagram π heven σ S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    funext B
    apply Subtype.ext
    exact congrFun (ComponentAssembly.assembleDiagram_injective π heven σ S
      (a₁ := fun B => (F B).1) (a₂ := fun B => (G B).1) (congrArg Subtype.val h)) B
  · rintro ⟨d, hlayout⟩
    let e := ComponentAssembly.legEquiv (r := r) π heven σ S
    let P := d.pairing.transport e.symm
    have hreach := (ComponentAssembly.layout_iff_reachable π heven σ S d.vertexGraph).1 hlayout
    have hP (p : _) : (P.partner p).1 = p.1 := by
      have hp : d.vertexGraph.Reachable
          (FiniteIndex.singletonBlockVertex (r := r) (d.pairing.partner (e.symm p)))
          (FiniteIndex.singletonBlockVertex (r := r) (e.symm p)) := by
        rw [d.vertexGraph_eq_ordered]
        exact d.pairing.vertexGraph_reachable_partner _ _
      change (e (d.pairing.partner (e.symm p))).1 = p.1
      simpa only [ComponentAssembly.vertexEquiv_vertexOfLeg, e, Equiv.apply_symm_apply] using
        (hreach _ _).1 hp
    let F (B : π.parts) :
        VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (B.1.card / 2) N
          (ComponentAssembly.interactionBlock σ S B) :=
      VertexDiagram.EvenBlocks.ofData
        (fun i => d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩))
        (fun v => d.vertexLabel ((ComponentAssembly.interactionEquiv σ S).symm ⟨B, v⟩))
        (P.sigmaFiberPairing hP B)
    have hRound : (ComponentAssembly.assembleDiagram π heven σ) S F = d := by
      apply VertexDiagram.EvenBlocks.ext
      · funext i
        exact congrArg d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ComponentAssembly.interactionEquiv σ) S).symm_apply_apply v)
      · simp only [ComponentAssembly.assembleDiagram_pairing, F, VertexDiagram.EvenBlocks.ofData_pairing]
        rw [PairingOn.sigmaCongrRight_sigmaFiberPairing]
        exact d.pairing.transport_symm_transport e.symm
    refine ⟨fun B => ⟨F B, ?_⟩, Subtype.ext hRound⟩
    rw [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered]
    apply PairingOn.vertexGraph_sigmaCongrRight_transport_preconnected
      (fun C => (F C).pairing) e (ComponentAssembly.vertexEquiv π heven σ S)
      (FiniteIndex.singletonBlockVertex (r := r)) (fun _ => (FiniteIndex.singletonBlockVertex (r := r)))
      (ComponentAssembly.vertexEquiv_vertexOfLeg π heven σ S) ?_ B
    intro u v huv
    simpa only [← hRound, VertexDiagram.EvenBlocks.vertexGraph_eq_ordered,
      ComponentAssembly.assembleDiagram_pairing] using (hreach u v).2 huv

end

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ComponentAssembly.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      d.1.vertexGraph.componentPartitionAlong Sum.inl = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π data.2 := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // d.1.vertexGraph.componentPartitionAlong Sum.inl = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.1.1.vertexGraph d.1.2).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [d.2]))
  let zOf (d : P) := e fun i => reindex d
    ⟨_, d.1.1.vertexGraph.componentBlock_mem_componentPartition (.inr ⟨i, Finset.mem_univ i⟩)⟩
  let layout (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N)
      (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :=
    d.vertexGraph.componentPartition = Finpartition.fibers (externalBlockOwner π (ComponentAssembly.interactionOwner z.2 S))
  have layout_iff (z) (d : P) : zOf d = z ↔ layout z d.1.1 := by
    unfold zOf layout
    rw [← e.eq_symm_apply, funext_iff, componentPartition_eq_externalBlockOwner_fibers_iff]
    exact ⟨fun h => ⟨d.2, fun v => congrArg Subtype.val (h v.1)⟩,
      fun h i => Subtype.ext (h.2 ⟨i, Finset.mem_univ i⟩)⟩
  let fiberEquiv (z) : {d : P // zOf d = z} ≃ Subtype (layout z) :=
    (Equiv.subtypeEquivRight (layout_iff z)).trans <|
      (Equiv.subtypeSubtypeEquivSubtype (q := fun d : V => layout z d.1)
        (fun {_} h => ((componentPartition_eq_externalBlockOwner_fibers_iff π _ _).mp h).1)).trans <|
      Equiv.subtypeSubtypeEquivSubtype
        (fun {_} => hasNoVacuumComponent_of_externalBlockOwner_fibers π _ _)
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      (ComponentAssembly.connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm)

end Common
end SecondQuantization
