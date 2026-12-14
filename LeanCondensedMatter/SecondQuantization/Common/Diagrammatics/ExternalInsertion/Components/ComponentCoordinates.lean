import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Component coordinates for external-insertion diagrams

An externally even partition and an assignment of interaction vertices to its
blocks determine an actual disjoint decomposition of *all flattened legs*.
Unlike restricting the components of a pre-existing diagram, this construction
starts from the external source partition and an independent interaction-slot
assignment. It is statistics-independent.

The coordinate equivalences use the source partition and the existing family
slot shuffle directly. No separate layout object is introduced.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

/-- The interaction vertices assigned to a particular external block. -/
def ExternalInsertion.interactionBlock
    {ι : Type*} [DecidableEq ι] {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (B : ι) : Finset (Fin N) :=
  S.filter (fun v => (σ.slotEquiv.symm v).1 = B)

/-- Canonical increasing external source slots, grouped by a partition into
independent even-sized blocks. -/
noncomputable def ExternalInsertion.sourceEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    Fin (2 * E) ≃
      Σ B : π.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) := by
  classical
  refine ((Equiv.subtypeUnivEquiv
    (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans
      π.equivSigmaParts).trans ?_
  exact Equiv.sigmaCongrRight (fun B =>
    ((B.1.orderIsoOfFin
      (Nat.two_mul_div_two_of_even (heven B)).symm).symm).toEquiv)

/-- The inverse block source equivalence is the canonical increasing
enumeration of the partition block. In particular, component restriction
does not introduce an additional permutation of the fermionic source legs. -/
theorem ExternalInsertion.sourceEquiv_symm_apply
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    (ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩ =
      ((B.1.orderIsoOfFin
        (Nat.two_mul_div_two_of_even (heven B)).symm) i).1 := by
  rfl

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
noncomputable def ExternalInsertion.interactionEquiv
    {ι : Type*} [DecidableEq ι] {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥((ExternalInsertion.interactionBlock σ) S B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (fun v => (σ.slotEquiv.symm v.1).1) ((ExternalInsertion.interactionBlock σ) S)
    (fun _ _ hv => (Finset.mem_filter.mp hv).1)
    (fun B v => by
      simp only [ExternalInsertion.interactionBlock, Finset.mem_filter, v.2, true_and])

section Family

variable {ι : Type*} {S : Finset (Fin N)}
    {pairs : ι → ℕ} {slots : ι → Finset (Fin N)}
    (source : Fin (2 * E) ≃ Σ B : ι, Fin (2 * pairs B))
    (interaction : ↥S ≃ Σ B : ι, ↥(slots B))

/-- Flatten arbitrary independently assigned sectors. In particular, a block
may have zero external pairs but nonempty interaction slots. No partition of
the external vertices into nonempty parts is required. -/
noncomputable def ExternalInsertion.familyLegEquiv :
    Fin (2 * (2 * S.card + E)) ≃
      Σ B : ι, Fin (2 * (2 * (slots B).card + pairs B)) := by
  classical
  let eInt := (interaction.prodCongr (Equiv.refl (Fin 4))).trans
    (Equiv.sigmaProdDistrib (fun B : ι => ↥(slots B)) (Fin 4))
  exact ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr source eInt)).trans <|
    (Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (fun B =>
      (externalInsertionLegEquiv (pairs B) (slots B)).symm))

/-- Vertex coordinates associated with the same arbitrary family of sectors. -/
noncomputable def ExternalInsertion.familyVertexEquiv :
    ExternalInsertionVertex E S ≃ Σ B : ι, ExternalInsertionVertex (pairs B) (slots B) :=
  (Equiv.sumCongr source interaction).trans (Equiv.sigmaSumDistrib _ _).symm

@[simp]
theorem ExternalInsertion.familyLegEquiv_externalLeg (e : Fin (2 * E)) :
    ExternalInsertion.familyLegEquiv source interaction (externalInsertionExternalLeg E S e) =
      ⟨(source e).1,
        externalInsertionExternalLeg (pairs (source e).1) (slots (source e).1) (source e).2⟩ := by
  simp [ExternalInsertion.familyLegEquiv, externalInsertionExternalLeg, Equiv.sigmaSumDistrib, Sigma.map]

@[simp]
theorem ExternalInsertion.familyLegEquiv_interactionLeg (v : ↥S) (i : Fin 4) :
    ExternalInsertion.familyLegEquiv source interaction (externalInsertionInteractionLeg (E := E) v i) =
      ⟨(interaction v).1,
        externalInsertionInteractionLeg (E := pairs (interaction v).1) (interaction v).2 i⟩ := by
  simp [ExternalInsertion.familyLegEquiv, externalInsertionInteractionLeg, Equiv.sigmaSumDistrib, Sigma.map]

/-- The family leg and vertex equivalences retain the same incident vertex. -/
theorem ExternalInsertion.familyVertexEquiv_vertexOfLeg (leg : Fin (2 * (2 * S.card + E))) :
    ExternalInsertion.familyVertexEquiv source interaction (externalInsertionVertexOfLeg leg) =
      ⟨(ExternalInsertion.familyLegEquiv source interaction leg).1,
        externalInsertionVertexOfLeg (ExternalInsertion.familyLegEquiv source interaction leg).2⟩ := by
  classical
  obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E S).symm.surjective leg
  cases x with
  | inl e =>
      rw [show (externalInsertionLegEquiv E S).symm (Sum.inl e) =
        externalInsertionExternalLeg E S e from rfl]
      rw [ExternalInsertion.familyLegEquiv_externalLeg]
      simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]
  | inr p =>
      obtain ⟨v, i⟩ := p
      rw [show (externalInsertionLegEquiv E S).symm (Sum.inr (v, i)) =
        externalInsertionInteractionLeg (E := E) v i from rfl]
      rw [ExternalInsertion.familyLegEquiv_interactionLeg]
      simp [ExternalInsertion.familyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]

/-- Assemble an arbitrary family of paired diagrams in its given source and
interaction coordinates, without assuming that the local diagrams are connected
or that every block has an external leg. -/
noncomputable def ExternalInsertion.assembleFamily
    {ExternalLabel InternalLabel : Type*}
    (F : ∀ B : ι, ExternalInsertionDiagram ExternalLabel InternalLabel (pairs B) N (slots B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData
    (fun i => (F (source i).1).externalLabel (source i).2)
    (fun v => (F (interaction v).1).vertexLabel (interaction v).2)
    ((PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
      (ExternalInsertion.familyLegEquiv source interaction))

/-- The family assembly is closed under the local pairing of every block,
including blocks without external legs. -/
@[simp]
theorem ExternalInsertion.assembleFamily_partner
    {ExternalLabel InternalLabel : Type*}
    (F : ∀ B : ι, ExternalInsertionDiagram ExternalLabel InternalLabel (pairs B) N (slots B))
    (B : ι) (i : Fin (2 * (2 * (slots B).card + pairs B))) :
    (ExternalInsertion.assembleFamily source interaction F).pairing.partner
        ((ExternalInsertion.familyLegEquiv source interaction).symm ⟨B, i⟩) =
      (ExternalInsertion.familyLegEquiv source interaction).symm ⟨B, (F B).pairing.partner i⟩ := by
  simp [ExternalInsertion.assembleFamily]

end Family

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N)

/-- A **concrete** equivalence between the full flattened legs and the
disjoint union of each independently specified external block's flattened
legs. Both external-slot order and interaction-vertex identity are retained. -/
noncomputable def ExternalInsertion.legEquiv (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      Σ B : π.parts,
        Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card +
          ((B : Finset (Fin (2 * E))).card / 2))) :=
  ExternalInsertion.familyLegEquiv (ExternalInsertion.sourceEquiv π heven)
    (ExternalInsertion.interactionEquiv σ S)

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
noncomputable def ExternalInsertion.vertexEquiv (S : Finset (Fin N)) :
    ExternalInsertionVertex E S ≃
      Σ B : π.parts,
        ExternalInsertionVertex
          ((B : Finset (Fin (2 * E))).card / 2) ((ExternalInsertion.interactionBlock σ) S B) :=
  ExternalInsertion.familyVertexEquiv (ExternalInsertion.sourceEquiv π heven)
    (ExternalInsertion.interactionEquiv σ S)

@[simp]
theorem ExternalInsertion.vertexEquiv_external (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (ExternalInsertion.vertexEquiv π heven σ) S (Sum.inl e) =
      ⟨((ExternalInsertion.sourceEquiv π heven) e).1, Sum.inl ((ExternalInsertion.sourceEquiv π heven) e).2⟩ := by
  rfl

@[simp]
theorem ExternalInsertion.vertexEquiv_interaction (S : Finset (Fin N))
    (v : ↥S) :
    (ExternalInsertion.vertexEquiv π heven σ) S (Sum.inr v) =
      ⟨((ExternalInsertion.interactionEquiv σ) S v).1,
        Sum.inr ((ExternalInsertion.interactionEquiv σ) S v).2⟩ := by
  rfl

/-- The leg equivalence assigns each external insertion to its exact
source-partition block, retaining its increasing local external slot. -/
@[simp]
theorem ExternalInsertion.legEquiv_externalLeg (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (ExternalInsertion.legEquiv π heven σ) S (externalInsertionExternalLeg E S e) =
      ⟨((ExternalInsertion.sourceEquiv π heven) e).1,
        externalInsertionExternalLeg
          (((ExternalInsertion.sourceEquiv π heven) e).1.1.card / 2)
          ((ExternalInsertion.interactionBlock σ) S ((ExternalInsertion.sourceEquiv π heven) e).1)
          ((ExternalInsertion.sourceEquiv π heven) e).2⟩ := by
  exact ExternalInsertion.familyLegEquiv_externalLeg
    (ExternalInsertion.sourceEquiv π heven) (ExternalInsertion.interactionEquiv σ S) e

/-- The leg equivalence assigns each quartic leg to its vertex's block,
without changing the quartic local leg index. -/
@[simp]
theorem ExternalInsertion.legEquiv_interactionLeg (S : Finset (Fin N))
    (v : ↥S) (i : Fin 4) :
    (ExternalInsertion.legEquiv π heven σ) S (externalInsertionInteractionLeg (E := E) v i) =
      ⟨((ExternalInsertion.interactionEquiv σ) S v).1,
        externalInsertionInteractionLeg
          (E := (((ExternalInsertion.interactionEquiv σ) S v).1.1.card / 2))
          ((ExternalInsertion.interactionEquiv σ) S v).2 i⟩ := by
  exact ExternalInsertion.familyLegEquiv_interactionLeg
    (ExternalInsertion.sourceEquiv π heven) (ExternalInsertion.interactionEquiv σ S) v i

/-- An independently assigned local external leg is embedded at its
original ambient source slot, in increasing source-partition order. -/
theorem ExternalInsertion.legEquiv_symm_externalLeg (S : Finset (Fin N))
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    ((ExternalInsertion.legEquiv π heven σ) S).symm
      ⟨B, externalInsertionExternalLeg
        ((B : Finset (Fin (2 * E))).card / 2)
        ((ExternalInsertion.interactionBlock σ) S B) i⟩ =
      externalInsertionExternalLeg E S ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩) := by
  apply ((ExternalInsertion.legEquiv π heven σ) S).injective
  rw [Equiv.apply_symm_apply, (ExternalInsertion.legEquiv_externalLeg π heven σ),
    Equiv.apply_symm_apply]

/-- An independently assigned local quartic leg is embedded at the
same physical interaction vertex and with the same four-leg index. -/
theorem ExternalInsertion.legEquiv_symm_interactionLeg (S : Finset (Fin N))
    (B : π.parts)
    (v : ↥((ExternalInsertion.interactionBlock σ) S B)) (i : Fin 4) :
    ((ExternalInsertion.legEquiv π heven σ) S).symm
      ⟨B, externalInsertionInteractionLeg
        (E := ((B : Finset (Fin (2 * E))).card / 2)) v i⟩ =
      externalInsertionInteractionLeg (E := E)
        (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩) i := by
  apply ((ExternalInsertion.legEquiv π heven σ) S).injective
  rw [Equiv.apply_symm_apply, (ExternalInsertion.legEquiv_interactionLeg π heven σ),
    Equiv.apply_symm_apply]

/-- Every independent local Wick block embeds its **entire** flattened
fermion-leg sequence in strictly increasing ambient order. This is
stronger than preserving source insertion order alone: it preserves
the relative order of all quartic legs, including blocks without
interaction vertices. -/
theorem ExternalInsertion.blockLegEmbedding_strictMono (S : Finset (Fin N))
    (B : π.parts) :
    StrictMono (fun p : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card +
        ((B : Finset (Fin (2 * E))).card / 2))) =>
      ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩) := by
  classical
  let T := (ExternalInsertion.interactionBlock σ) S B
  have hTS : T ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).1
  refine externalInsertionLegMap_strictMono hTS
    (fun p => ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩)
    (fun e => (ExternalInsertion.sourceEquiv π heven).symm ⟨B, e⟩) ?_ ?_ ?_
  · intro e f hef
    change (ExternalInsertion.sourceEquiv π heven).symm ⟨B, e⟩ < (ExternalInsertion.sourceEquiv π heven).symm ⟨B, f⟩
    rw [(ExternalInsertion.sourceEquiv_symm_apply π heven) B e, (ExternalInsertion.sourceEquiv_symm_apply π heven) B f]
    exact (B.1.orderIsoOfFin
      (Nat.two_mul_div_two_of_even (heven B)).symm).strictMono hef
  · exact (ExternalInsertion.legEquiv_symm_externalLeg π heven σ) S B
  · intro v l
    rw [(ExternalInsertion.legEquiv_symm_interactionLeg π heven σ) S B v l]
    congr 1

/-- A leg and its incident vertex have exactly the same independent
external-block owner. More strongly, the vertex inside that block is
preserved by the two canonical equivalences. -/
theorem ExternalInsertion.vertexEquiv_vertexOfLeg (S : Finset (Fin N))
    (leg : Fin (2 * (2 * S.card + E))) :
    (ExternalInsertion.vertexEquiv π heven σ) S (externalInsertionVertexOfLeg leg) =
      ⟨((ExternalInsertion.legEquiv π heven σ) S leg).1,
        externalInsertionVertexOfLeg ((ExternalInsertion.legEquiv π heven σ) S leg).2⟩ :=
  ExternalInsertion.familyVertexEquiv_vertexOfLeg
    (ExternalInsertion.sourceEquiv π heven) (ExternalInsertion.interactionEquiv σ S) leg

/-- The block selected by the increasing source-slot equivalence is
precisely the part of the prescribed partition containing that source. -/
@[simp]
theorem ExternalInsertion.sourceEquiv_fst (e : Fin (2 * E)) :
    (((ExternalInsertion.sourceEquiv π heven) e).1 : Finset (Fin (2 * E))) =
      π.part e := by
  rfl

open Classical in
/-- The ordinary partition of all vertices prescribed by the external blocks
and their interaction fibers. The partition is independent of the labels and pairings. -/
noncomputable def ExternalInsertion.vertexPartition (S : Finset (Fin N)) :
    Finpartition (Finset.univ : Finset (ExternalInsertionVertex E S)) :=
  Finpartition.ofSetoid {
    r := fun v w => ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = ((ExternalInsertion.vertexEquiv π heven σ) S w).1
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  }

/-- The prescribed partition is the fiber partition of the vertex coordinates. -/
theorem ExternalInsertion.mem_vertexPartition_part (S : Finset (Fin N))
    (v w : ExternalInsertionVertex E S) :
    w ∈ ((ExternalInsertion.vertexPartition π heven σ) S).part v ↔
      ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = ((ExternalInsertion.vertexEquiv π heven σ) S w).1 := by
  classical
  unfold ExternalInsertion.vertexPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- The external projection of a prescribed full vertex block is exactly
the external partition block containing the same vertex. -/
theorem ExternalInsertion.vertexPartition_part_toLeft (S : Finset (Fin N))
    (v : ExternalInsertionVertex E S) :
    (((ExternalInsertion.vertexPartition π heven σ) S).part v).toLeft =
      (((ExternalInsertion.vertexEquiv π heven σ) S v).1 : Finset (Fin (2 * E))) := by
  classical
  ext e
  rw [Finset.mem_toLeft, (ExternalInsertion.mem_vertexPartition_part π heven σ),
    (ExternalInsertion.vertexEquiv_external π heven σ)]
  change ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = ((ExternalInsertion.sourceEquiv π heven) e).1 ↔ _
  rw [eq_comm, Subtype.ext_iff, (ExternalInsertion.sourceEquiv_fst π heven)]
  exact π.part_eq_iff_mem ((ExternalInsertion.vertexEquiv π heven σ) S v).1.2

/-- Assemble the labelled diagrams using the disjoint union of their pairings
in the canonical leg coordinates. -/
noncomputable def ExternalInsertion.assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        (B.1.card / 2) N (ExternalInsertion.interactionBlock σ S B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertion.assembleFamily (ExternalInsertion.sourceEquiv π heven)
    (ExternalInsertion.interactionEquiv σ S) F

/-- Connected local pairings recover the prescribed full vertex partition.
The graph argument uses the general pairing-fiber embedding directly. -/
theorem ExternalInsertion.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        (B.1.card / 2) N (ExternalInsertion.interactionBlock σ S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (ExternalInsertion.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      ExternalInsertion.vertexPartition π heven σ S := by
  let d := ExternalInsertion.assembleDiagram π heven σ S F
  let e := ExternalInsertion.legEquiv π heven σ S
  let v := ExternalInsertion.vertexEquiv π heven σ S
  have h := ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ S
  have hreach (a b : ExternalInsertionVertex E S) :
      d.vertexGraph.Reachable a b ↔ (v a).1 = (v b).1 := by
    simp only [d, ExternalInsertionDiagram.vertexGraph, ExternalInsertion.assembleDiagram,
      ExternalInsertion.assembleFamily, ExternalInsertionDiagram.ofData_pairing]
    exact PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff
      (fun B => (F B).pairing) e v externalInsertionVertexOfLeg
      (fun _ => externalInsertionVertexOfLeg) h hconnected a b
  apply Finpartition.eq_of_part_eq_on
  intro a _
  ext b
  change b ∈ d.vertexGraph.componentBlock a ↔ _
  rw [d.vertexGraph.mem_componentBlock, d.vertexGraph.reachable_comm,
    hreach, ExternalInsertion.mem_vertexPartition_part π heven σ]

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_externalLabel
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel
        ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i := by
  change (F ((ExternalInsertion.sourceEquiv π heven) ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)).1).externalLabel
    ((ExternalInsertion.sourceEquiv π heven) ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_vertexLabel
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts) (v : ↥((ExternalInsertion.interactionBlock σ) S B)) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexLabel
        (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v := by
  change (F (((ExternalInsertion.interactionEquiv σ) S) (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)).1).vertexLabel
    (((ExternalInsertion.interactionEquiv σ) S) (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- An assembled pairing stays in the specified external block on both
ends of every pair, and its within-block partner is the original local
pairing partner. This is the independent-block counterpart of the
component-restriction partner theorem. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_partner
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts)
    (i : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card +
      ((B : Finset (Fin (2 * E))).card / 2)))) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).pairing.partner
        (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, i⟩) =
      ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, (F B).pairing.partner i⟩ := by
  exact ExternalInsertion.assembleFamily_partner
    (ExternalInsertion.sourceEquiv π heven) (ExternalInsertion.interactionEquiv σ S) F B i

end

end Common
end SecondQuantization
