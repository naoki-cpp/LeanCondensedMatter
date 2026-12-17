import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.Restriction
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction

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
  let T := (ComponentAssembly.interactionBlock σ) S B
  have hTS : T ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).1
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

/-- Connected local pairings recover the prescribed full vertex partition.
The graph argument uses the general pairing-fiber embedding directly. -/
theorem ComponentAssembly.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.card / 2) N (ComponentAssembly.interactionBlock σ S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      assignedVertexPartition π (ComponentAssembly.interactionOwner σ S) := by
  let d := ComponentAssembly.assembleDiagram π heven σ S F
  let e := ComponentAssembly.legEquiv (r := r) π heven σ S
  let v := ComponentAssembly.vertexEquiv π heven σ S
  have h := ComponentAssembly.vertexEquiv_vertexOfLeg (r := r) π heven σ S
  simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered] at hconnected
  have hreach (a b : (Fin (2 * E) ⊕ ↥S)) :
      d.vertexGraph.Reachable a b ↔ (v a).1 = (v b).1 := by
    simp only [d, VertexDiagram.EvenBlocks.vertexGraph_eq_ordered, ComponentAssembly.assembleDiagram_pairing]
    exact PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff
      (fun B => (F B).pairing) e v (FiniteIndex.singletonBlockVertex (r := r))
      (fun _ => (FiniteIndex.singletonBlockVertex (r := r))) h hconnected a b
  apply Finpartition.eq_of_part_eq_on
  intro a _
  ext b
  change b ∈ d.vertexGraph.componentBlock a ↔ _
  rw [d.vertexGraph.mem_componentBlock, d.vertexGraph.reachable_comm,
    hreach, mem_assignedVertexPartition_part]
  simp only [v, ComponentAssembly.vertexEquiv_fst]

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
        ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i := by
  change (F ((ComponentAssembly.sourceEquiv π heven) ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)).1).externalLabel
    ((ComponentAssembly.sourceEquiv π heven) ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)).2 = _
  rw [Equiv.apply_symm_apply]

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
        (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v := by
  change (F (((ComponentAssembly.interactionEquiv σ) S) (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩)).1).vertexLabel
    (((ComponentAssembly.interactionEquiv σ) S) (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩)).2 = _
  rw [Equiv.apply_symm_apply]


end

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N)

/-- An assigned component is exactly the fiber of its external block. -/
private theorem ComponentAssembly.mem_component_iff_vertexOwner
    (S : Finset (Fin N)) (G : SimpleGraph ((Fin (2 * E) ⊕ ↥S)))
    (hpart : G.componentPartition = assignedVertexPartition π (ComponentAssembly.interactionOwner σ S))
    (C : G.componentPartition.parts) (B : π.parts) (hB : C.1.toLeft = B.1)
    (v : (Fin (2 * E) ⊕ ↥S)) :
    v ∈ C.1 ↔ externalBlockOwner π (ComponentAssembly.interactionOwner σ S) v = B := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (π.ne_bot B.2)
  have hCe : Sum.inl e ∈ C.1 := Finset.mem_toLeft.mp (hB.symm ▸ he)
  have howner : externalBlockOwner π (ComponentAssembly.interactionOwner σ S) (.inl e) = B :=
    Subtype.ext ((π.part_eq_iff_mem B.2).2 he)
  rw [← G.componentPartition.part_eq_of_mem C.2 hCe, hpart, mem_assignedVertexPartition_part,
    howner, eq_comm]

/-- The interaction sector is the fiber assigned to the component's external block. -/
theorem ComponentAssembly.componentInteractionSector_eq
    (S : Finset (Fin N)) (G : SimpleGraph ((Fin (2 * E) ⊕ ↥S)))
    (hpart : G.componentPartition = assignedVertexPartition π (ComponentAssembly.interactionOwner σ S))
    (C : G.componentPartition.parts) (B : π.parts) (hB : C.1.toLeft = B.1) :
    interactionSector C.1 = ComponentAssembly.interactionBlock σ S B :=
  interactionSector_eq_filter C.1 (fun v => (σ.slotEquiv.symm v).1 = B) fun v =>
    ComponentAssembly.mem_component_iff_vertexOwner π σ S G hpart C B hB (.inr v)

/-- Independent block assembly is **injective on the complete labelled
diagram data**: all local external labels, interaction labels and pairing
partners can be recovered from the assembled diagram.

This is the essential inverse-information statement for arbitrary external
partitions, separate from the remaining proof that connected local diagrams
produce exactly the prescribed graph component partition. -/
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
      assignedVertexPartition π (ComponentAssembly.interactionOwner σ S))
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
    let e := d.componentLegShuffle.ownerFiberEquiv C
    refine ⟨k (e ⟨l, ho⟩), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨l, ho⟩)
  apply PairingOn.ext
  apply Equiv.ext
  intro i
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
noncomputable def ComponentAssembly.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π σ ≃
      {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition =
          assignedVertexPartition π (ComponentAssembly.interactionOwner σ Finset.univ)} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ComponentAssembly.assembleDiagram π heven σ S (fun B => (F B).1),
      ComponentAssembly.componentPartition_assembleDiagram π heven σ S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        (ComponentAssembly.assembleDiagram π heven σ) S (fun B => (F B).1) =
          (ComponentAssembly.assembleDiagram π heven σ) S (fun B => (G B).1) :=
      congrArg Subtype.val h
    have hf := (ComponentAssembly.assembleDiagram_injective π heven σ) S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨d, hlayout⟩
    let e := ComponentAssembly.legEquiv (r := r) π heven σ S
    let P := d.pairing.transport e.symm
    have howner (p : Fin (2 * (r * S.card + E))) :
        (e (d.pairing.partner p)).1 = (e p).1 := by
      have hm : (FiniteIndex.singletonBlockVertex (r := r)) (d.pairing.partner p) ∈
          d.vertexGraph.componentPartition.part ((FiniteIndex.singletonBlockVertex (r := r)) p) :=
        (d.vertexGraph.mem_componentBlock _ _).2 (by
          rw [d.vertexGraph_eq_ordered]
          exact d.pairing.vertexGraph_reachable_partner _ p)
      rw [hlayout, mem_assignedVertexPartition_part,
        ← ComponentAssembly.vertexEquiv_fst π heven σ, ← ComponentAssembly.vertexEquiv_fst π heven σ,
        ComponentAssembly.vertexEquiv_vertexOfLeg, ComponentAssembly.vertexEquiv_vertexOfLeg] at hm
      exact hm.symm
    have hP (p : _) : (P.partner p).1 = p.1 := by
      change (e (d.pairing.partner (e.symm p))).1 = p.1
      rw [howner, Equiv.apply_symm_apply]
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
    have hr : d.vertexGraph.Reachable u v := by
      apply (d.vertexGraph.mem_componentBlock v u).1
      change u ∈ d.vertexGraph.componentPartition.part v
      rw [hlayout, mem_assignedVertexPartition_part]
      simpa only [ComponentAssembly.vertexEquiv_fst] using huv.symm
    rw [← hRound] at hr
    rw [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered] at hr
    rw [ComponentAssembly.assembleDiagram_pairing] at hr
    exact hr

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
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π data.2 := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.1.1.vertexGraph d.1.2).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [d.2]))
  let component (d : P) (v : (Fin (2 * E) ⊕ ↥S)) :
      d.1.1.vertexGraph.componentPartition.parts :=
    ⟨d.1.1.vertexGraph.componentBlock v,
      d.1.1.vertexGraph.componentBlock_mem_componentPartition v⟩
  let zOf (d : P) := e (fun i => reindex d (component d (.inr ⟨i, Finset.mem_univ i⟩)))
  let layout (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N)
      (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :=
    d.vertexGraph.componentPartition = assignedVertexPartition π (ComponentAssembly.interactionOwner z.2 S)
  have layout_iff (z) (d : P) : zOf d = z ↔ layout z d.1.1 := by
    unfold zOf layout
    rw [← e.eq_symm_apply, funext_iff, componentPartition_eq_assignedVertexPartition_iff]
    exact ⟨fun h => ⟨d.2, fun v => congrArg Subtype.val (h v.1)⟩,
      fun h i => Subtype.ext (h.2 ⟨i, Finset.mem_univ i⟩)⟩
  let fiberEquiv (z) : {d : P // zOf d = z} ≃ Subtype (layout z) :=
    (Equiv.subtypeEquivRight (layout_iff z)).trans <|
      (Equiv.subtypeSubtypeEquivSubtype (q := fun d : V => layout z d.1)
        (fun {_} h => ((componentPartition_eq_assignedVertexPartition_iff π _ _).mp h).1)).trans <|
      Equiv.subtypeSubtypeEquivSubtype
        (fun {_} => hasNoVacuumComponent_of_assignedVertexPartition π _ _)
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      (ComponentAssembly.connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm)

end Common
end SecondQuantization
