import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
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

The vertex assignment only uses the source partition and interaction owners.
Even cardinality is required for the flattened Wick legs, not for the assignment.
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

/-- Each retained interaction slot has the owner specified by the ambient shuffle. -/
def ExternalInsertion.interactionOwner
    {ι : Type*} {size : ι → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (v : ↥S) : ι := (σ.slotEquiv.symm v.1).1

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
  exact Equiv.sigmaCongrRight fun B => (B.1.evenOrderIso (heven B)).symm.toEquiv

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
noncomputable def ExternalInsertion.interactionEquiv
    {ι : Type*} [DecidableEq ι] {size : ι → ℕ}
    (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥((ExternalInsertion.interactionBlock σ) S B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (ExternalInsertion.interactionOwner σ S) (ExternalInsertion.interactionBlock σ S)
    (fun _ _ hv => (Finset.mem_filter.mp hv).1)
    (fun B v => by
      simp only [ExternalInsertion.interactionBlock, ExternalInsertion.interactionOwner,
        Finset.mem_filter, v.2, true_and])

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
  FiniteIndex.singletonBlockFamilyEquiv (r := 2) (ExternalInsertion.sourceEquiv π heven)
    (ExternalInsertion.interactionEquiv σ S)

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
noncomputable def ExternalInsertion.vertexEquiv (S : Finset (Fin N)) :
    ExternalInsertionVertex E S ≃
      Σ B : π.parts,
        ExternalInsertionVertex
          ((B : Finset (Fin (2 * E))).card / 2) ((ExternalInsertion.interactionBlock σ) S B) :=
  FiniteIndex.singletonBlockFamilyVertexEquiv (ExternalInsertion.sourceEquiv π heven)
    (ExternalInsertion.interactionEquiv σ S)

/-- The first coordinate is the external block owner, independently of local order. -/
theorem ExternalInsertion.vertexEquiv_fst (S : Finset (Fin N)) (v : ExternalInsertionVertex E S) :
    (ExternalInsertion.vertexEquiv π heven σ S v).1 =
      externalBlockOwner π (ExternalInsertion.interactionOwner σ S) v := by
  cases v <;> rfl

/-- An independently assigned local external leg is embedded at its
original ambient source slot, in increasing source-partition order. -/
theorem ExternalInsertion.legEquiv_symm_externalLeg (S : Finset (Fin N))
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    ((ExternalInsertion.legEquiv π heven σ) S).symm
      ⟨B, FiniteIndex.singletonIndex
        ((B : Finset (Fin (2 * E))).card / 2)
        ((ExternalInsertion.interactionBlock σ) S B) i⟩ =
      FiniteIndex.singletonIndex (r := 2) E S ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩) := by
  apply ((ExternalInsertion.legEquiv π heven σ) S).injective
  rw [Equiv.apply_symm_apply, ExternalInsertion.legEquiv,
    FiniteIndex.singletonBlockFamilyEquiv_singletonIndex, Equiv.apply_symm_apply]

/-- An independently assigned local quartic leg is embedded at the
same physical interaction vertex and with the same four-leg index. -/
theorem ExternalInsertion.legEquiv_symm_interactionLeg (S : Finset (Fin N))
    (B : π.parts)
    (v : ↥((ExternalInsertion.interactionBlock σ) S B)) (i : Fin 4) :
    ((ExternalInsertion.legEquiv π heven σ) S).symm
      ⟨B, FiniteIndex.blockIndex
        (E := ((B : Finset (Fin (2 * E))).card / 2)) v i⟩ =
      FiniteIndex.blockIndex (r := 2) (E := E)
        (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩) i := by
  apply ((ExternalInsertion.legEquiv π heven σ) S).injective
  rw [Equiv.apply_symm_apply, ExternalInsertion.legEquiv,
    FiniteIndex.singletonBlockFamilyEquiv_blockIndex, Equiv.apply_symm_apply]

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
  refine FiniteIndex.singletonBlockMap_strictMono (r := 2) hTS
    (fun p => ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, p⟩)
    (fun e => (ExternalInsertion.sourceEquiv π heven).symm ⟨B, e⟩) ?_ ?_ ?_
  · exact fun _ _ h => (B.1.evenOrderIso (heven B)).strictMono h
  · exact (ExternalInsertion.legEquiv_symm_externalLeg π heven σ) S B
  · intro v l
    rw [(ExternalInsertion.legEquiv_symm_interactionLeg π heven σ) S B v l]
    congr 1

/-- A leg and its incident vertex have exactly the same independent
external-block owner. More strongly, the vertex inside that block is
preserved by the two canonical equivalences. -/
theorem ExternalInsertion.vertexEquiv_vertexOfLeg (S : Finset (Fin N))
    (leg : Fin (2 * (2 * S.card + E))) :
    (ExternalInsertion.vertexEquiv π heven σ) S ((FiniteIndex.singletonBlockVertex (r := 2)) leg) =
      ⟨((ExternalInsertion.legEquiv π heven σ) S leg).1,
        (FiniteIndex.singletonBlockVertex (r := 2)) ((ExternalInsertion.legEquiv π heven σ) S leg).2⟩ :=
  FiniteIndex.singletonBlockFamilyVertexEquiv_vertex
    (ExternalInsertion.sourceEquiv π heven) (ExternalInsertion.interactionEquiv σ S) leg

/-- Assemble the labelled diagrams using the disjoint union of their pairings
in the canonical leg coordinates. -/
noncomputable def ExternalInsertion.assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        (B.1.card / 2) N (ExternalInsertion.interactionBlock σ S B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.ofData
    (fun i => (F (ExternalInsertion.sourceEquiv π heven i).1).externalLabel
      (ExternalInsertion.sourceEquiv π heven i).2)
    (fun v => (F (ExternalInsertion.interactionEquiv σ S v).1).vertexLabel
      (ExternalInsertion.interactionEquiv σ S v).2)
    ((PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
      (ExternalInsertion.legEquiv π heven σ S))

@[simp]
theorem ExternalInsertion.assembleDiagram_pairing
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        (B.1.card / 2) N (ExternalInsertion.interactionBlock σ S B)) :
    (ExternalInsertion.assembleDiagram π heven σ S F).pairing =
      (PairingOn.sigmaCongrRight fun B => (F B).pairing).transport
        (ExternalInsertion.legEquiv π heven σ S) :=
  ExternalInsertionDiagram.ofData_pairing _ _ _

/-- Connected local pairings recover the prescribed full vertex partition.
The graph argument uses the general pairing-fiber embedding directly. -/
theorem ExternalInsertion.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        (B.1.card / 2) N (ExternalInsertion.interactionBlock σ S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (ExternalInsertion.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      assignedVertexPartition π (ExternalInsertion.interactionOwner σ S) := by
  let d := ExternalInsertion.assembleDiagram π heven σ S F
  let e := ExternalInsertion.legEquiv π heven σ S
  let v := ExternalInsertion.vertexEquiv π heven σ S
  have h := ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ S
  simp only [ExternalInsertionDiagram.vertexGraph_eq_ordered] at hconnected
  have hreach (a b : ExternalInsertionVertex E S) :
      d.vertexGraph.Reachable a b ↔ (v a).1 = (v b).1 := by
    simp only [d, ExternalInsertionDiagram.vertexGraph_eq_ordered, ExternalInsertion.assembleDiagram_pairing]
    exact PairingOn.vertexGraph_sigmaCongrRight_transport_reachable_iff
      (fun B => (F B).pairing) e v (FiniteIndex.singletonBlockVertex (r := 2))
      (fun _ => (FiniteIndex.singletonBlockVertex (r := 2))) h hconnected a b
  apply Finpartition.eq_of_part_eq_on
  intro a _
  ext b
  change b ∈ d.vertexGraph.componentBlock a ↔ _
  rw [d.vertexGraph.mem_componentBlock, d.vertexGraph.reachable_comm,
    hreach, mem_assignedVertexPartition_part]
  simp only [v, ExternalInsertion.vertexEquiv_fst]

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


end

end Common
end SecondQuantization
