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

/-- Independent assembly data: every external block has even cardinality,
and each interaction vertex is assigned to exactly one external block.
This covers precisely the vacuum-free block layouts needed for the
nonempty-even external-source moment formula. -/
structure ExternalInsertionBlockLayout (E N : ℕ) where
  /-- Prescribed partition of all external fermion slots. -/
  partition : Finpartition (Finset.univ : Finset (Fin (2 * E)))
  /-- Physical pairing parity: each external block contains an even number of legs. -/
  evenBlocks : ∀ B : partition.parts, Even (B : Finset (Fin (2 * E))).card
  /-- Assignment of ambient interaction vertices to external partition blocks. -/
  interactionOwner : Fin N → partition.parts

variable {E N : ℕ}

/-- The interaction vertices assigned to a particular external block. -/
noncomputable def ExternalInsertionBlockLayout.interactionBlock
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (B : layout.partition.parts) : Finset (Fin N) := by
  classical
  exact S.filter (fun v => layout.interactionOwner v = B)

/-- Canonical increasing external source slots, grouped by a partition into
independent even-sized blocks. -/
noncomputable def ExternalInsertionBlockLayout.sourceEquiv
    (layout : ExternalInsertionBlockLayout E N) :
    Fin (2 * E) ≃
      Σ B : layout.partition.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) := by
  classical
  refine ((Equiv.subtypeUnivEquiv
    (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans
      layout.partition.equivSigmaParts).trans ?_
  exact Equiv.sigmaCongrRight (fun B =>
    ((B.1.orderIsoOfFin
      (Nat.two_mul_div_two_of_even (layout.evenBlocks B)).symm).symm).toEquiv)

/-- The inverse block source equivalence is the canonical increasing
enumeration of the partition block. In particular, component restriction
does not introduce an additional permutation of the fermionic source legs. -/
theorem ExternalInsertionBlockLayout.sourceEquiv_symm_apply
    (layout : ExternalInsertionBlockLayout E N)
    (B : layout.partition.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    layout.sourceEquiv.symm ⟨B, i⟩ =
      ((B.1.orderIsoOfFin
        (Nat.two_mul_div_two_of_even (layout.evenBlocks B)).symm) i).1 := by
  rfl

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
noncomputable def ExternalInsertionBlockLayout.interactionEquiv
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : layout.partition.parts, ↥(layout.interactionBlock S B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (fun v => layout.interactionOwner v.1) (layout.interactionBlock S)
    (fun _ _ hv => (Finset.mem_filter.mp hv).1)
    (fun B v => by
      simp only [ExternalInsertionBlockLayout.interactionBlock, Finset.mem_filter, v.2, true_and])

/-- A **concrete** equivalence between the full flattened legs and the
disjoint union of each independently specified external block's flattened
legs. Both external-slot order and interaction-vertex identity are retained. -/
noncomputable def ExternalInsertionBlockLayout.legEquiv
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      Σ B : layout.partition.parts,
        Fin (2 * (2 * (layout.interactionBlock S B).card +
          ((B : Finset (Fin (2 * E))).card / 2))) := by
  classical
  let eExt := layout.sourceEquiv
  let eInt : (↥S × Fin 4) ≃
      Σ B : layout.partition.parts,
        ↥(layout.interactionBlock S B) × Fin 4 :=
    ((layout.interactionEquiv S).prodCongr (Equiv.refl (Fin 4))).trans
      (Equiv.sigmaProdDistrib
        (fun B : layout.partition.parts => ↥(layout.interactionBlock S B)) (Fin 4))
  let eSum := Equiv.sumCongr eExt eInt
  let eSigma : ((Σ B : layout.partition.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) ⊕
      (Σ B : layout.partition.parts,
        ↥(layout.interactionBlock S B) × Fin 4)) ≃
      Σ B : layout.partition.parts,
        Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) ⊕
          (↥(layout.interactionBlock S B) × Fin 4) := (Equiv.sigmaSumDistrib _ _).symm
  exact ((externalInsertionLegEquiv E S).trans eSum).trans <|
    eSigma.trans (Equiv.sigmaCongrRight (fun B =>
      (externalInsertionLegEquiv
        ((B : Finset (Fin (2 * E))).card / 2)
        (layout.interactionBlock S B)).symm))

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
noncomputable def ExternalInsertionBlockLayout.vertexEquiv
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    ExternalInsertionVertex E S ≃
      Σ B : layout.partition.parts,
        ExternalInsertionVertex
          ((B : Finset (Fin (2 * E))).card / 2) (layout.interactionBlock S B) :=
  (Equiv.sumCongr layout.sourceEquiv (layout.interactionEquiv S)).trans
    (Equiv.sigmaSumDistrib _ _).symm

@[simp]
theorem ExternalInsertionBlockLayout.vertexEquiv_external
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    layout.vertexEquiv S (Sum.inl e) =
      ⟨(layout.sourceEquiv e).1, Sum.inl (layout.sourceEquiv e).2⟩ := by
  rfl

@[simp]
theorem ExternalInsertionBlockLayout.vertexEquiv_interaction
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v : ↥S) :
    layout.vertexEquiv S (Sum.inr v) =
      ⟨(layout.interactionEquiv S v).1,
        Sum.inr (layout.interactionEquiv S v).2⟩ := by
  rfl

/-- The leg equivalence assigns each external insertion to its exact
source-partition block, retaining its increasing local external slot. -/
@[simp]
theorem ExternalInsertionBlockLayout.legEquiv_externalLeg
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    layout.legEquiv S (externalInsertionExternalLeg E S e) =
      ⟨(layout.sourceEquiv e).1,
        externalInsertionExternalLeg
          ((layout.sourceEquiv e).1.1.card / 2)
          (layout.interactionBlock S (layout.sourceEquiv e).1)
          (layout.sourceEquiv e).2⟩ := by
  simp [ExternalInsertionBlockLayout.legEquiv, externalInsertionExternalLeg,
    Equiv.sigmaSumDistrib, Sigma.map]

/-- The leg equivalence assigns each quartic leg to its vertex's block,
without changing the quartic local leg index. -/
@[simp]
theorem ExternalInsertionBlockLayout.legEquiv_interactionLeg
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v : ↥S) (i : Fin 4) :
    layout.legEquiv S (externalInsertionInteractionLeg (E := E) v i) =
      ⟨(layout.interactionEquiv S v).1,
        externalInsertionInteractionLeg
          (E := ((layout.interactionEquiv S v).1.1.card / 2))
          (layout.interactionEquiv S v).2 i⟩ := by
  simp [ExternalInsertionBlockLayout.legEquiv, externalInsertionInteractionLeg,
    Equiv.sigmaSumDistrib, Sigma.map]

/-- An independently assigned local external leg is embedded at its
original ambient source slot, in increasing source-partition order. -/
theorem ExternalInsertionBlockLayout.legEquiv_symm_externalLeg
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (B : layout.partition.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    (layout.legEquiv S).symm
      ⟨B, externalInsertionExternalLeg
        ((B : Finset (Fin (2 * E))).card / 2)
        (layout.interactionBlock S B) i⟩ =
      externalInsertionExternalLeg E S (layout.sourceEquiv.symm ⟨B, i⟩) := by
  apply (layout.legEquiv S).injective
  rw [Equiv.apply_symm_apply, layout.legEquiv_externalLeg,
    Equiv.apply_symm_apply]

/-- An independently assigned local quartic leg is embedded at the
same physical interaction vertex and with the same four-leg index. -/
theorem ExternalInsertionBlockLayout.legEquiv_symm_interactionLeg
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (B : layout.partition.parts)
    (v : ↥(layout.interactionBlock S B)) (i : Fin 4) :
    (layout.legEquiv S).symm
      ⟨B, externalInsertionInteractionLeg
        (E := ((B : Finset (Fin (2 * E))).card / 2)) v i⟩ =
      externalInsertionInteractionLeg (E := E)
        ((layout.interactionEquiv S).symm ⟨B, v⟩) i := by
  apply (layout.legEquiv S).injective
  rw [Equiv.apply_symm_apply, layout.legEquiv_interactionLeg,
    Equiv.apply_symm_apply]

/-- Every independent local Wick block embeds its **entire** flattened
fermion-leg sequence in strictly increasing ambient order. This is
stronger than preserving source insertion order alone: it preserves
the relative order of all quartic legs, including blocks without
interaction vertices. -/
theorem ExternalInsertionBlockLayout.blockLegEmbedding_strictMono
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (B : layout.partition.parts) :
    StrictMono (fun p : Fin (2 * (2 * (layout.interactionBlock S B).card +
        ((B : Finset (Fin (2 * E))).card / 2))) =>
      (layout.legEquiv S).symm ⟨B, p⟩) := by
  classical
  let T := layout.interactionBlock S B
  have hTS : T ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).1
  refine externalInsertionLegMap_strictMono hTS
    (fun p => (layout.legEquiv S).symm ⟨B, p⟩)
    (fun e => layout.sourceEquiv.symm ⟨B, e⟩) ?_ ?_ ?_
  · intro e f hef
    change layout.sourceEquiv.symm ⟨B, e⟩ < layout.sourceEquiv.symm ⟨B, f⟩
    rw [layout.sourceEquiv_symm_apply B e, layout.sourceEquiv_symm_apply B f]
    exact (B.1.orderIsoOfFin
      (Nat.two_mul_div_two_of_even (layout.evenBlocks B)).symm).strictMono hef
  · exact layout.legEquiv_symm_externalLeg S B
  · intro v l
    rw [layout.legEquiv_symm_interactionLeg S B v l]
    congr 1

/-- A leg and its incident vertex have exactly the same independent
external-block owner. More strongly, the vertex inside that block is
preserved by the two canonical equivalences. -/
theorem ExternalInsertionBlockLayout.vertexEquiv_vertexOfLeg
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (leg : Fin (2 * (2 * S.card + E))) :
    layout.vertexEquiv S (externalInsertionVertexOfLeg leg) =
      ⟨(layout.legEquiv S leg).1,
        externalInsertionVertexOfLeg (layout.legEquiv S leg).2⟩ := by
  classical
  cases hleg : externalInsertionLegEquiv E S leg with
  | inl e =>
    have heq : leg = externalInsertionExternalLeg E S e := by
      apply (externalInsertionLegEquiv E S).injective
      simpa [externalInsertionExternalLeg] using hleg
    rw [heq]
    rw [layout.legEquiv_externalLeg]
    simp
  | inr p =>
    obtain ⟨v, i⟩ := p
    have heq : leg = externalInsertionInteractionLeg (E := E) v i := by
      apply (externalInsertionLegEquiv E S).injective
      simpa [externalInsertionInteractionLeg] using hleg
    rw [heq]
    rw [layout.legEquiv_interactionLeg]
    simp

/-- The block selected by the increasing source-slot equivalence is
precisely the part of the prescribed partition containing that source. -/
@[simp]
theorem ExternalInsertionBlockLayout.sourceEquiv_fst
    (layout : ExternalInsertionBlockLayout E N) (e : Fin (2 * E)) :
    ((layout.sourceEquiv e).1 : Finset (Fin (2 * E))) =
      layout.partition.part e := by
  rfl

open Classical in
/-- The ordinary partition of all vertices prescribed by the external blocks
and their interaction fibers. The partition is independent of the labels and pairings. -/
noncomputable def ExternalInsertionBlockLayout.vertexPartition
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    Finpartition (Finset.univ : Finset (ExternalInsertionVertex E S)) :=
  Finpartition.ofSetoid {
    r := fun v w => (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  }

/-- The prescribed partition is the fiber partition of the vertex coordinates. -/
theorem ExternalInsertionBlockLayout.mem_vertexPartition_part
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v w : ExternalInsertionVertex E S) :
    w ∈ (layout.vertexPartition S).part v ↔
      (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1 := by
  classical
  unfold ExternalInsertionBlockLayout.vertexPartition
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- The external projection of a prescribed full vertex block is exactly
the external partition block containing the same vertex. -/
theorem ExternalInsertionBlockLayout.vertexPartition_part_toLeft
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (v : ExternalInsertionVertex E S) :
    ((layout.vertexPartition S).part v).toLeft =
      ((layout.vertexEquiv S v).1 : Finset (Fin (2 * E))) := by
  classical
  ext e
  rw [Finset.mem_toLeft, layout.mem_vertexPartition_part,
    layout.vertexEquiv_external]
  change (layout.vertexEquiv S v).1 = (layout.sourceEquiv e).1 ↔ _
  rw [eq_comm, Subtype.ext_iff, layout.sourceEquiv_fst]
  exact layout.partition.part_eq_iff_mem (layout.vertexEquiv S v).1.2

/-- Each prescribed full vertex part is identified by its external sector. -/
noncomputable def ExternalInsertionBlockLayout.vertexPartitionEquiv
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N)) :
    (layout.vertexPartition S).parts ≃ layout.partition.parts := by
  classical
  let π := layout.vertexPartition S
  have hm (C : π.parts) : C.1.toLeft ∈ layout.partition.parts := by
    obtain ⟨v, _, hv⟩ := π.part_surjOn C.2
    rw [← hv, layout.vertexPartition_part_toLeft]
    exact (layout.vertexEquiv S v).1.2
  refine Equiv.ofBijective (fun C : π.parts => ⟨C.1.toLeft, hm C⟩) ⟨?_, ?_⟩
  · intro C D h
    obtain ⟨v, _, hC⟩ := π.part_surjOn C.2
    obtain ⟨w, _, hD⟩ := π.part_surjOn D.2
    have he : (layout.vertexEquiv S v).1 = (layout.vertexEquiv S w).1 := by
      apply Subtype.ext
      rw [← layout.vertexPartition_part_toLeft S v,
        ← layout.vertexPartition_part_toLeft S w, hC, hD]
      exact congrArg Subtype.val h
    apply Subtype.ext
    rw [← hC]
    apply (π.part_eq_iff_mem D.2).2
    rw [← hD, layout.mem_vertexPartition_part]
    exact he.symm
  · intro B
    obtain ⟨e, _, he⟩ := layout.partition.part_surjOn B.2
    refine ⟨⟨π.part (Sum.inl e), π.part_mem.2 (Finset.mem_univ _)⟩, Subtype.ext ?_⟩
    change (π.part (Sum.inl e)).toLeft = B.1
    rw [layout.vertexPartition_part_toLeft, layout.vertexEquiv_external,
      layout.sourceEquiv_fst, he]

@[simp]
theorem ExternalInsertionBlockLayout.vertexPartitionEquiv_apply
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (C : (layout.vertexPartition S).parts) :
    ((layout.vertexPartitionEquiv S C : layout.partition.parts) :
      Finset (Fin (2 * E))) = C.1.toLeft := rfl

/-- Assemble intrinsic component diagrams on the actual finite vertex
partition, retaining the original flattened coordinate identity. -/
private noncomputable def ExternalInsertionBlockLayout.assembleNative
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B)) :
    {D : ExternalVertexDiagram ExternalLabel InternalLabel (fun _ => Fin 4) E S //
      D = ExternalInsertionDiagram.vertexDiagramEquiv ({ externalLabel := fun i =>
        (F (layout.sourceEquiv i).1).externalLabel (layout.sourceEquiv i).2
      vertexLabel := fun v =>
        (F (layout.interactionEquiv S v).1).vertexLabel (layout.interactionEquiv S v).2
      pairing := (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
        (layout.legEquiv S) } : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) ∧
      ((∀ B, (F B).vertexGraph.Preconnected) →
        D.1.vertexGraph.componentPartitionOn = layout.vertexPartition S)} := by
  let a (i : Fin (2 * E)) :=
    (F (layout.sourceEquiv i).1).externalLabel (layout.sourceEquiv i).2
  let q (v : ↥S) :=
    (F (layout.interactionEquiv S v).1).vertexLabel (layout.interactionEquiv S v).2
  let labels := externalInsertionCombinedLabel a q
  let j := ((externalInsertionLegEquiv E S).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)).trans
    (externalInsertionCombinedLegEquiv (fun _ => Fin 4) a q)
  let π := layout.vertexPartition S
  let r := layout.vertexPartitionEquiv S
  let L (B : layout.partition.parts) :=
    Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))
  let k : (Σ C : π.parts, L (r C)) ≃ Σ B : layout.partition.parts, L B :=
    Equiv.sigmaCongrLeft (β := L) r
  let e := (j.symm.trans (layout.legEquiv S)).trans k.symm
  let d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
    ⟨a, q, (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
      (layout.legEquiv S)⟩
  have h (p : Σ v : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
      Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
        (labels v)) :
      (e p).1 = (π.equivSigmaParts p.1).1 := by
    apply r.injective
    have hr : r (e p).1 = (layout.legEquiv S (j.symm p)).1 :=
      congrArg Sigma.fst (k.apply_symm_apply (layout.legEquiv S (j.symm p)))
    rw [hr]
    apply Subtype.ext
    rw [layout.vertexPartitionEquiv_apply]
    change ((layout.legEquiv S (j.symm p)).1 : Finset (Fin (2 * E))) =
      (π.part p.1.1).toLeft
    rw [layout.vertexPartition_part_toLeft]
    have hv := d.vertexDiagramLegEquiv_vertex (j.symm p)
    change (j (j.symm p)).1.1 = externalInsertionVertexOfLeg (j.symm p) at hv
    rw [Equiv.apply_symm_apply] at hv
    rw [hv, layout.vertexEquiv_vertexOfLeg]
  let G := VertexDiagram.coordinateComponentFamily π labels
    (fun C => (F (r C)).pairing) e h
  have hP : PairingOn.sigmaCongrRight (fun C : π.parts => (F (r C)).pairing) =
      (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport k := by
    apply PairingOn.ext
    apply Equiv.ext
    rintro ⟨C, p⟩
    change Sigma.mk C ((F (r C)).pairing.partner p) =
      k.symm ⟨r C, (F (r C)).pairing.partner p⟩
    exact (k.symm_apply_apply ⟨C, (F (r C)).pairing.partner p⟩).symm
  have he : e.trans k = j.symm.trans (layout.legEquiv S) := by
    ext p
    exact k.apply_symm_apply _
  have hpair : (PairingOn.sigmaCongrRight (fun C : π.parts => (F (r C)).pairing)).transport e =
      (ExternalInsertionDiagram.vertexDiagramEquiv d).1.pairing := by
    rw [hP, PairingOn.transport_trans, he, d.vertexDiagram_pairing, PairingOn.transport_trans]
    rfl
  have hD : VertexDiagram.reassemble π G =
      (ExternalInsertionDiagram.vertexDiagramEquiv d).1 := by
    change VertexDiagram.reassemble π
      (VertexDiagram.coordinateComponentFamily π labels
        (fun C => (F (r C)).pairing) e h) = _
    rw [VertexDiagram.reassemble_coordinateComponentFamily, hpair]
  refine ⟨⟨VertexDiagram.reassemble π G, ?_⟩, ?_⟩
  · rw [hD]
    exact (ExternalInsertionDiagram.vertexDiagramEquiv d).2
  · refine ⟨Subtype.ext hD, ?_⟩
    intro hconnected
    let V (B : layout.partition.parts) :=
      ExternalInsertionVertex (B.1.card / 2) (layout.interactionBlock S B)
    let kv : (Σ C : π.parts, V (r C)) ≃ Σ B : layout.partition.parts, V B :=
      Equiv.sigmaCongrLeft (β := V) r
    let v := ((Equiv.subtypeUnivEquiv
      (fun x : ExternalInsertionVertex E S => Finset.mem_univ x)).trans
        (layout.vertexEquiv S)).trans kv.symm
    have hv (x : ↥(Finset.univ : Finset (ExternalInsertionVertex E S))) :
        (v x).1 = (π.equivSigmaParts x).1 := by
      apply r.injective
      have hr : r (v x).1 = (layout.vertexEquiv S x.1).1 :=
        congrArg Sigma.fst (kv.apply_symm_apply (layout.vertexEquiv S x.1))
      rw [hr]
      apply Subtype.ext
      rw [layout.vertexPartitionEquiv_apply]
      exact (layout.vertexPartition_part_toLeft S x.1).symm
    have hi (p : Σ x : ↥(Finset.univ : Finset (ExternalInsertionVertex E S)),
        Sum.elim (fun _ : ExternalLabel => PUnit) (fun _ : InternalLabel => Fin 4)
          (labels x)) :
        v p.1 = ⟨(e p).1, externalInsertionVertexOfLeg (e p).2⟩ := by
      apply kv.injective
      have hp := d.vertexDiagramLegEquiv_vertex (j.symm p)
      change (j (j.symm p)).1.1 = externalInsertionVertexOfLeg (j.symm p) at hp
      rw [Equiv.apply_symm_apply] at hp
      have hk : k (e p) = layout.legEquiv S (j.symm p) :=
        k.apply_symm_apply _
      have hh := congrArg (fun x : Σ B : layout.partition.parts, L B =>
        (⟨x.1, externalInsertionVertexOfLeg x.2⟩ : Σ B : layout.partition.parts, V B)) hk
      change layout.vertexEquiv S p.1.1 =
        ⟨r (e p).1, externalInsertionVertexOfLeg (e p).2⟩
      rw [hp, layout.vertexEquiv_vertexOfLeg]
      exact hh.symm
    exact VertexDiagram.componentPartition_reassemble π G
      (VertexDiagram.coordinateComponentFamily_isConnected π labels
        (fun C => (F (r C)).pairing) e h v hv
        (fun _ => externalInsertionVertexOfLeg) hi (fun C => hconnected (r C)))

/-- Reassemble local diagrams using ordinary vertex-diagram reassembly. -/
noncomputable def ExternalInsertionBlockLayout.assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.vertexDiagramEquiv.symm (layout.assembleNative S F).1

/-- Native reassembly retains the original flattened coordinate formula. -/
theorem ExternalInsertionBlockLayout.assembleDiagram_eq
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B)) :
    layout.assembleDiagram S F = ({ externalLabel := fun i =>
        (F (layout.sourceEquiv i).1).externalLabel (layout.sourceEquiv i).2
      vertexLabel := fun v =>
        (F (layout.interactionEquiv S v).1).vertexLabel (layout.interactionEquiv S v).2
      pairing := (PairingOn.sigmaCongrRight (fun B => (F B).pairing)).transport
        (layout.legEquiv S) } : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) := by
  unfold ExternalInsertionBlockLayout.assembleDiagram
  rw [(layout.assembleNative S F).2.1, Equiv.symm_apply_apply]

/-- Connected reassembly recovers the prescribed partition by the native
vertex-diagram component decomposition theorem. -/
theorem ExternalInsertionBlockLayout.componentPartition_assembleDiagram
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected) :
    (layout.assembleDiagram S F).vertexGraph.componentPartition =
      layout.vertexPartition S := by
  rw [← (layout.assembleDiagram S F).vertexDiagram_componentPartition]
  unfold ExternalInsertionBlockLayout.assembleDiagram
  rw [Equiv.apply_symm_apply]
  exact (layout.assembleNative S F).2.2 hconnected

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ExternalInsertionBlockLayout.assembleDiagram_externalLabel
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (B : layout.partition.parts)
    (i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2))) :
    (layout.assembleDiagram S F).externalLabel
        (layout.sourceEquiv.symm ⟨B, i⟩) = (F B).externalLabel i := by
  rw [layout.assembleDiagram_eq]
  change (F (layout.sourceEquiv (layout.sourceEquiv.symm ⟨B, i⟩)).1).externalLabel
    (layout.sourceEquiv (layout.sourceEquiv.symm ⟨B, i⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ExternalInsertionBlockLayout.assembleDiagram_vertexLabel
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (B : layout.partition.parts) (v : ↥(layout.interactionBlock S B)) :
    (layout.assembleDiagram S F).vertexLabel
        ((layout.interactionEquiv S).symm ⟨B, v⟩) = (F B).vertexLabel v := by
  rw [layout.assembleDiagram_eq]
  change (F ((layout.interactionEquiv S) ((layout.interactionEquiv S).symm ⟨B, v⟩)).1).vertexLabel
    ((layout.interactionEquiv S) ((layout.interactionEquiv S).symm ⟨B, v⟩)).2 = _
  rw [Equiv.apply_symm_apply]

/-- An assembled pairing stays in the specified external block on both
ends of every pair, and its within-block partner is the original local
pairing partner. This is the independent-block counterpart of the
component-restriction partner theorem. -/
@[simp]
theorem ExternalInsertionBlockLayout.assembleDiagram_partner
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) (S : Finset (Fin N))
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N (layout.interactionBlock S B))
    (B : layout.partition.parts)
    (i : Fin (2 * (2 * (layout.interactionBlock S B).card +
      ((B : Finset (Fin (2 * E))).card / 2)))) :
    (layout.assembleDiagram S F).pairing.partner
        ((layout.legEquiv S).symm ⟨B, i⟩) =
      (layout.legEquiv S).symm ⟨B, (F B).pairing.partner i⟩ := by
  rw [layout.assembleDiagram_eq]
  simp

end Common
end SecondQuantization
