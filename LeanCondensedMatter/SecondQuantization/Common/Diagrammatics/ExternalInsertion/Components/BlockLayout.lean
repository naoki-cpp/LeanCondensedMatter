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
# Reassembling external-insertion diagrams over independent external blocks

An externally even partition and an assignment of interaction vertices to its
blocks determine an actual disjoint decomposition of *all flattened legs*.
Unlike restricting the components of a pre-existing diagram, this construction
starts from the external source partition and an independent interaction-slot
assignment. It is statistics-independent.

For preconnected local vertex graphs, the assembled pairing has exactly the
prescribed external-component partition. Conversely, a vacuum-free physical
diagram with a chosen external anchor determines a block layout whose
restrictions reassemble the original labels and pairing.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

/-- The interaction vertices assigned to a particular external block. -/
noncomputable def ExternalInsertion.interactionBlock
    {ι : Type*} {size : ι → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (B : ι) : Finset (Fin N) := by
  classical
  exact S.filter (fun v => (σ.slotEquiv.symm v).1 = B)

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
    {ι : Type*} {size : ι → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥((ExternalInsertion.interactionBlock σ) S B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (fun v => (σ.slotEquiv.symm v.1).1) ((ExternalInsertion.interactionBlock σ) S)
    (fun _ _ hv => (Finset.mem_filter.mp hv).1)
    (fun B v => by
      simp only [ExternalInsertion.interactionBlock, Finset.mem_filter, v.2, true_and])

/-- A **concrete** equivalence between the full flattened legs and the
disjoint union of each independently specified external block's flattened
legs. Both external-slot order and interaction-vertex identity are retained. -/
noncomputable def ExternalInsertion.legEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      Σ B : π.parts,
        Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card +
          ((B : Finset (Fin (2 * E))).card / 2))) := by
  classical
  let eExt := (ExternalInsertion.sourceEquiv π heven)
  let eInt : (↥S × Fin 4) ≃
      Σ B : π.parts,
        ↥((ExternalInsertion.interactionBlock σ) S B) × Fin 4 :=
    (((ExternalInsertion.interactionEquiv σ) S).prodCongr (Equiv.refl (Fin 4))).trans
      (Equiv.sigmaProdDistrib
        (fun B : π.parts => ↥((ExternalInsertion.interactionBlock σ) S B)) (Fin 4))
  let eSum := Equiv.sumCongr eExt eInt
  let eSigma : ((Σ B : π.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) ⊕
      (Σ B : π.parts,
        ↥((ExternalInsertion.interactionBlock σ) S B) × Fin 4)) ≃
      Σ B : π.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) ⊕
          (↥((ExternalInsertion.interactionBlock σ) S B) × Fin 4) := (Equiv.sigmaSumDistrib _ _).symm
  exact ((externalInsertionLegEquiv E S).trans eSum).trans <|
    eSigma.trans (Equiv.sigmaCongrRight (fun B =>
      (externalInsertionLegEquiv
        ((B : Finset (Fin (2 * E))).card / 2)
        ((ExternalInsertion.interactionBlock σ) S B)).symm))

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
noncomputable def ExternalInsertion.vertexEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ExternalInsertionVertex E S ≃
      Σ B : π.parts,
        ExternalInsertionVertex
          ((B : Finset (Fin (2 * E))).card / 2) ((ExternalInsertion.interactionBlock σ) S B) :=
  (Equiv.sumCongr (ExternalInsertion.sourceEquiv π heven) ((ExternalInsertion.interactionEquiv σ) S)).trans
    (Equiv.sigmaSumDistrib _ _).symm

@[simp]
theorem ExternalInsertion.vertexEquiv_external
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (ExternalInsertion.vertexEquiv π heven σ) S (Sum.inl e) =
      ⟨((ExternalInsertion.sourceEquiv π heven) e).1, Sum.inl ((ExternalInsertion.sourceEquiv π heven) e).2⟩ := by
  rfl

@[simp]
theorem ExternalInsertion.vertexEquiv_interaction
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (v : ↥S) :
    (ExternalInsertion.vertexEquiv π heven σ) S (Sum.inr v) =
      ⟨((ExternalInsertion.interactionEquiv σ) S v).1,
        Sum.inr ((ExternalInsertion.interactionEquiv σ) S v).2⟩ := by
  rfl

/-- The leg equivalence assigns each external insertion to its exact
source-partition block, retaining its increasing local external slot. -/
@[simp]
theorem ExternalInsertion.legEquiv_externalLeg
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (ExternalInsertion.legEquiv π heven σ) S (externalInsertionExternalLeg E S e) =
      ⟨((ExternalInsertion.sourceEquiv π heven) e).1,
        externalInsertionExternalLeg
          (((ExternalInsertion.sourceEquiv π heven) e).1.1.card / 2)
          ((ExternalInsertion.interactionBlock σ) S ((ExternalInsertion.sourceEquiv π heven) e).1)
          ((ExternalInsertion.sourceEquiv π heven) e).2⟩ := by
  simp [ExternalInsertion.legEquiv, externalInsertionExternalLeg,
    Equiv.sigmaSumDistrib, Sigma.map]

/-- The leg equivalence assigns each quartic leg to its vertex's block,
without changing the quartic local leg index. -/
@[simp]
theorem ExternalInsertion.legEquiv_interactionLeg
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (v : ↥S) (i : Fin 4) :
    (ExternalInsertion.legEquiv π heven σ) S (externalInsertionInteractionLeg (E := E) v i) =
      ⟨((ExternalInsertion.interactionEquiv σ) S v).1,
        externalInsertionInteractionLeg
          (E := (((ExternalInsertion.interactionEquiv σ) S v).1.1.card / 2))
          ((ExternalInsertion.interactionEquiv σ) S v).2 i⟩ := by
  simp [ExternalInsertion.legEquiv, externalInsertionInteractionLeg,
    Equiv.sigmaSumDistrib, Sigma.map]

/-- An independently assigned local external leg is embedded at its
original ambient source slot, in increasing source-partition order. -/
theorem ExternalInsertion.legEquiv_symm_externalLeg
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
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
theorem ExternalInsertion.legEquiv_symm_interactionLeg
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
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
theorem ExternalInsertion.blockLegEmbedding_strictMono
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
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
theorem ExternalInsertion.vertexEquiv_vertexOfLeg
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (leg : Fin (2 * (2 * S.card + E))) :
    (ExternalInsertion.vertexEquiv π heven σ) S (externalInsertionVertexOfLeg leg) =
      ⟨((ExternalInsertion.legEquiv π heven σ) S leg).1,
        externalInsertionVertexOfLeg ((ExternalInsertion.legEquiv π heven σ) S leg).2⟩ := by
  classical
  cases hleg : externalInsertionLegEquiv E S leg with
  | inl e =>
    have heq : leg = externalInsertionExternalLeg E S e := by
      apply (externalInsertionLegEquiv E S).injective
      simpa [externalInsertionExternalLeg] using hleg
    rw [heq]
    rw [(ExternalInsertion.legEquiv_externalLeg π heven σ)]
    simp
  | inr p =>
    obtain ⟨v, i⟩ := p
    have heq : leg = externalInsertionInteractionLeg (E := E) v i := by
      apply (externalInsertionLegEquiv E S).injective
      simpa [externalInsertionInteractionLeg] using hleg
    rw [heq]
    rw [(ExternalInsertion.legEquiv_interactionLeg π heven σ)]
    simp

/-- The block selected by the increasing source-slot equivalence is
precisely the part of the prescribed partition containing that source. -/
@[simp]
theorem ExternalInsertion.sourceEquiv_fst
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) (e : Fin (2 * E)) :
    (((ExternalInsertion.sourceEquiv π heven) e).1 : Finset (Fin (2 * E))) =
      π.part e := by
  rfl

open Classical in
/-- The ordinary partition of all vertices prescribed by the external blocks
and their interaction fibers. The partition is independent of the labels and pairings. -/
noncomputable def ExternalInsertion.vertexPartition
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    Finpartition (Finset.univ : Finset (ExternalInsertionVertex E S)) :=
  Finpartition.ofSetoid {
    r := fun v w => ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = ((ExternalInsertion.vertexEquiv π heven σ) S w).1
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  }

/-- The prescribed partition is the fiber partition of the vertex coordinates. -/
theorem ExternalInsertion.mem_vertexPartition_part
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (v w : ExternalInsertionVertex E S) :
    w ∈ ((ExternalInsertion.vertexPartition π heven σ) S).part v ↔
      ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = ((ExternalInsertion.vertexEquiv π heven σ) S w).1 := by
  classical
  unfold ExternalInsertion.vertexPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- The external projection of a prescribed full vertex block is exactly
the external partition block containing the same vertex. -/
theorem ExternalInsertion.vertexPartition_part_toLeft
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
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

/-- Each prescribed full vertex part is identified by its external sector. -/
noncomputable def ExternalInsertion.vertexPartitionEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N)) :
    ((ExternalInsertion.vertexPartition π heven σ) S).parts ≃ π.parts := by
  classical
  let ρ := ExternalInsertion.vertexPartition π heven σ S
  have hm (C : ρ.parts) : C.1.toLeft ∈ π.parts := by
    obtain ⟨v, _, hv⟩ := ρ.part_surjOn C.2
    rw [← hv, ExternalInsertion.vertexPartition_part_toLeft π heven σ]
    exact (ExternalInsertion.vertexEquiv π heven σ S v).1.2
  refine Equiv.ofBijective (fun C : ρ.parts => ⟨C.1.toLeft, hm C⟩) ⟨?_, ?_⟩
  · intro C D h
    obtain ⟨v, _, hC⟩ := ρ.part_surjOn C.2
    obtain ⟨w, _, hD⟩ := ρ.part_surjOn D.2
    have he : (ExternalInsertion.vertexEquiv π heven σ S v).1 =
        (ExternalInsertion.vertexEquiv π heven σ S w).1 := by
      apply Subtype.ext
      rw [← ExternalInsertion.vertexPartition_part_toLeft π heven σ S v,
        ← ExternalInsertion.vertexPartition_part_toLeft π heven σ S w, hC, hD]
      exact congrArg Subtype.val h
    apply Subtype.ext
    rw [← hC]
    apply (ρ.part_eq_iff_mem D.2).2
    rw [← hD, ExternalInsertion.mem_vertexPartition_part π heven σ]
    exact he.symm
  · intro B
    obtain ⟨e, _, he⟩ := π.part_surjOn B.2
    have hm' : ρ.part (Sum.inl e) ∈ ρ.parts := ρ.part_mem.2 (Finset.mem_univ _)
    refine ⟨⟨ρ.part (Sum.inl e), hm'⟩, Subtype.ext ?_⟩
    change (ρ.part (Sum.inl e)).toLeft = B.1
    rw [ExternalInsertion.vertexPartition_part_toLeft π heven σ,
      ExternalInsertion.vertexEquiv_external π heven σ,
      ExternalInsertion.sourceEquiv_fst π heven, he]

@[simp]
theorem ExternalInsertion.vertexPartitionEquiv_apply
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (C : ((ExternalInsertion.vertexPartition π heven σ) S).parts) :
    (((ExternalInsertion.vertexPartitionEquiv π heven σ) S C : π.parts) :
      Finset (Fin (2 * E))) = C.1.toLeft := rfl

/-- Assemble intrinsic component diagrams on the actual finite vertex
partition, retaining the original flattened coordinate identity. -/
private noncomputable def ExternalInsertion.assembleNative
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B)) :
    {D : ExternalVertexDiagram ExternalLabel InternalLabel (fun _ => Fin 4) E S //
      D = ExternalInsertionDiagram.vertexDiagramEquiv ({ externalLabel := fun i =>
        (F ((ExternalInsertion.sourceEquiv π heven) i).1).externalLabel ((ExternalInsertion.sourceEquiv π heven) i).2
      vertexLabel := fun v =>
        (F ((ExternalInsertion.interactionEquiv σ) S v).1).vertexLabel ((ExternalInsertion.interactionEquiv σ) S v).2
      pairing := (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
        ((ExternalInsertion.legEquiv π heven σ) S) } : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) ∧
      ((∀ B, (F B).vertexGraph.Preconnected) →
        D.1.vertexGraph.componentPartitionOn = (ExternalInsertion.vertexPartition π heven σ) S)} := by
  let a (i : Fin (2 * E)) :=
    (F ((ExternalInsertion.sourceEquiv π heven) i).1).externalLabel ((ExternalInsertion.sourceEquiv π heven) i).2
  let q (v : ↥S) :=
    (F ((ExternalInsertion.interactionEquiv σ) S v).1).vertexLabel ((ExternalInsertion.interactionEquiv σ) S v).2
  let labels := externalInsertionCombinedLabel a q
  let j := ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)).trans
    (externalInsertionCombinedLegEquiv (fun _ => Fin 4) a q)
  let ρ := (ExternalInsertion.vertexPartition π heven σ) S
  let r := (ExternalInsertion.vertexPartitionEquiv π heven σ) S
  let L (B : π.parts) :=
    Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))
  let k : (Σ C : ρ.parts, L (r C)) ≃ Σ B : π.parts, L B :=
    Equiv.sigmaCongrLeft (β := L) r
  let e := (j.symm.trans ((ExternalInsertion.legEquiv π heven σ) S)).trans k.symm
  let d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
    ⟨a, q, (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
      ((ExternalInsertion.legEquiv π heven σ) S)⟩
  have h (p : Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
      Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
        (labels v)) :
      (e p).1 = (ρ.equivSigmaParts p.1).1 := by
    apply r.injective
    have hr : r (e p).1 = ((ExternalInsertion.legEquiv π heven σ) S (j.symm p)).1 :=
      congrArg Sigma.fst (k.apply_symm_apply ((ExternalInsertion.legEquiv π heven σ) S (j.symm p)))
    rw [hr]
    apply Subtype.ext
    rw [(ExternalInsertion.vertexPartitionEquiv_apply π heven σ)]
    change (((ExternalInsertion.legEquiv π heven σ) S (j.symm p)).1 : Finset (Fin (2 * E))) =
      (ρ.part p.1.1).toLeft
    rw [(ExternalInsertion.vertexPartition_part_toLeft π heven σ)]
    have hv := d.vertexDiagramLegEquiv_vertex (j.symm p)
    change (j (j.symm p)).1.1 = externalInsertionVertexOfLeg (j.symm p) at hv
    rw [Equiv.apply_symm_apply] at hv
    rw [hv, (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ)]
  let G := VertexDiagram.coordinateComponentFamily ρ labels
    (fun C => (F (r C)).pairing) e h
  have hP : PairingOn.sigmaCongrRight (fun C : ρ.parts => (F (r C)).pairing) =
      (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport k := by
    apply PairingOn.ext
    apply Equiv.ext
    rintro ⟨C, p⟩
    change Sigma.mk C ((F (r C)).pairing.partner p) =
      k.symm ⟨r C, (F (r C)).pairing.partner p⟩
    exact (k.symm_apply_apply ⟨C, (F (r C)).pairing.partner p⟩).symm
  have he : e.trans k = j.symm.trans ((ExternalInsertion.legEquiv π heven σ) S) := by
    ext p
    exact k.apply_symm_apply _
  have hpair : (PairingOn.sigmaCongrRight (fun C : ρ.parts => (F (r C)).pairing)).transport e =
      (ExternalInsertionDiagram.vertexDiagramEquiv d).1.pairing := by
    rw [hP, PairingOn.transport_trans, he, d.vertexDiagram_pairing, PairingOn.transport_trans]
    rfl
  have hD : VertexDiagram.reassemble ρ G =
      (ExternalInsertionDiagram.vertexDiagramEquiv d).1 := by
    change VertexDiagram.reassemble ρ
      (VertexDiagram.coordinateComponentFamily ρ labels
        (fun C => (F (r C)).pairing) e h) = _
    rw [VertexDiagram.reassemble_coordinateComponentFamily, hpair]
  refine ⟨⟨VertexDiagram.reassemble ρ G, ?_⟩, ?_⟩
  · rw [hD]
    exact (ExternalInsertionDiagram.vertexDiagramEquiv d).2
  · refine ⟨Subtype.ext hD, ?_⟩
    intro hconnected
    let V (B : π.parts) :=
      ExternalInsertionVertex (B.1.card / 2) ((ExternalInsertion.interactionBlock σ) S B)
    let kv : (Σ C : ρ.parts, V (r C)) ≃ Σ B : π.parts, V B :=
      Equiv.sigmaCongrLeft (β := V) r
    let v := ((Equiv.subtypeUnivEquiv
      (fun x : ExternalInsertionVertex E S => Finset.mem_univ x)).trans
        ((ExternalInsertion.vertexEquiv π heven σ) S)).trans kv.symm
    have hv (x : ↥(Finset.univ : Finset (ExternalInsertionVertex E S))) :
        (v x).1 = (ρ.equivSigmaParts x).1 := by
      apply r.injective
      have hr : r (v x).1 = ((ExternalInsertion.vertexEquiv π heven σ) S x.1).1 :=
        congrArg Sigma.fst (kv.apply_symm_apply ((ExternalInsertion.vertexEquiv π heven σ) S x.1))
      rw [hr]
      apply Subtype.ext
      rw [(ExternalInsertion.vertexPartitionEquiv_apply π heven σ)]
      exact ((ExternalInsertion.vertexPartition_part_toLeft π heven σ) S x.1).symm
    have hi (p : Σ x : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          (labels x)) :
        v p.1 = ⟨(e p).1, externalInsertionVertexOfLeg (e p).2⟩ := by
      apply kv.injective
      have hp := d.vertexDiagramLegEquiv_vertex (j.symm p)
      change (j (j.symm p)).1.1 = externalInsertionVertexOfLeg (j.symm p) at hp
      rw [Equiv.apply_symm_apply] at hp
      have hk : k (e p) = (ExternalInsertion.legEquiv π heven σ) S (j.symm p) :=
        k.apply_symm_apply _
      have hh := congrArg (fun x : Σ B : π.parts, L B =>
        (⟨x.1, externalInsertionVertexOfLeg x.2⟩ : Σ B : π.parts, V B)) hk
      change (ExternalInsertion.vertexEquiv π heven σ) S p.1.1 =
        ⟨r (e p).1, externalInsertionVertexOfLeg (e p).2⟩
      rw [hp, (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ)]
      exact hh.symm
    exact VertexDiagram.componentPartition_reassemble ρ G
      (VertexDiagram.coordinateComponentFamily_isConnected ρ labels
        (fun C => (F (r C)).pairing) e h v hv
        (fun _ => externalInsertionVertexOfLeg) hi (fun C => hconnected (r C)))

/-- Reassemble local diagrams using ordinary vertex-diagram reassembly. -/
noncomputable def ExternalInsertion.assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.vertexDiagramEquiv.symm ((ExternalInsertion.assembleNative π heven σ) S F).1

/-- Native reassembly retains the original flattened coordinate formula. -/
theorem ExternalInsertion.assembleDiagram_eq
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B)) :
    (ExternalInsertion.assembleDiagram π heven σ) S F = ({ externalLabel := fun i =>
        (F ((ExternalInsertion.sourceEquiv π heven) i).1).externalLabel ((ExternalInsertion.sourceEquiv π heven) i).2
      vertexLabel := fun v =>
        (F ((ExternalInsertion.interactionEquiv σ) S v).1).vertexLabel ((ExternalInsertion.interactionEquiv σ) S v).2
      pairing := (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
        ((ExternalInsertion.legEquiv π heven σ) S) } : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) := by
  unfold ExternalInsertion.assembleDiagram
  rw [((ExternalInsertion.assembleNative π heven σ) S F).2.1, Equiv.symm_apply_apply]

/-- Connected reassembly recovers the prescribed partition by the native
vertex-diagram component decomposition theorem. -/
theorem ExternalInsertion.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexGraph.componentPartition =
      (ExternalInsertion.vertexPartition π heven σ) S := by
  rw [← ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexDiagram_componentPartition]
  unfold ExternalInsertion.assembleDiagram
  rw [Equiv.apply_symm_apply]
  exact ((ExternalInsertion.assembleNative π heven σ) S F).2.2 hconnected

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_externalLabel
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel
        ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i := by
  rw [(ExternalInsertion.assembleDiagram_eq π heven σ)]
  change (F ((ExternalInsertion.sourceEquiv π heven) ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)).1).externalLabel
    ((ExternalInsertion.sourceEquiv π heven) ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_vertexLabel
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts) (v : ↥((ExternalInsertion.interactionBlock σ) S B)) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).vertexLabel
        (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v := by
  rw [(ExternalInsertion.assembleDiagram_eq π heven σ)]
  change (F (((ExternalInsertion.interactionEquiv σ) S) (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)).1).vertexLabel
    (((ExternalInsertion.interactionEquiv σ) S) (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- An assembled pairing stays in the specified external block on both
ends of every pair, and its within-block partner is the original local
pairing partner. This is the independent-block counterpart of the
component-restriction partner theorem. -/
@[simp]
theorem ExternalInsertion.assembleDiagram_partner
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N) (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (B : π.parts)
    (i : Fin (2 * (2 * ((ExternalInsertion.interactionBlock σ) S B).card +
      ((B : Finset (Fin (2 * E))).card / 2)))) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).pairing.partner
        (((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, i⟩) =
      ((ExternalInsertion.legEquiv π heven σ) S).symm ⟨B, (F B).pairing.partner i⟩ := by
  rw [(ExternalInsertion.assembleDiagram_eq π heven σ)]
  simp

end Common
end SecondQuantization
