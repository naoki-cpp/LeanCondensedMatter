import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.InteractionSector
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentCoordinates
import Mathlib.Logic.Equiv.Basic
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph

set_option linter.style.header false

/-!
# Connected external-insertion diagram assemblies and finite sums

Component recovery and restriction for assembled labelled diagrams, connected-block family
equivalences, and the fixed external-partition bijection with interaction-size vectors and owner shuffles.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : FamilySlotShuffleTo size N)

/-- Project a prescribed full component partition onto the external vertices. -/
theorem ExternalInsertion.externalComponentPartition_eq
    (S : Finset (Fin N)) (G : SimpleGraph (ExternalInsertionVertex E S))
    (hpart : G.componentPartition = ExternalInsertion.vertexPartition π heven σ S) :
    externalComponentPartition G = π := by
  apply Finpartition.eq_of_part_eq_on
  intro e _
  rw [externalComponentPartition_part_eq_toLeft_componentBlock]
  change (G.componentPartition.part (Sum.inl e)).toLeft = _
  rw [hpart, ExternalInsertion.vertexPartition_part_toLeft π heven σ,
    ExternalInsertion.vertexEquiv_external π heven σ, ExternalInsertion.sourceEquiv_fst π heven]

/-- Membership in an actual component is determined by its external block
whenever the full graph partition agrees with the prescribed partition. -/
private theorem ExternalInsertion.mem_component_iff_vertexOwner
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1)
    (v : ExternalInsertionVertex E S) :
    v ∈ C.1 ↔ ((ExternalInsertion.vertexEquiv π heven σ) S v).1 = B := by
  obtain ⟨w, _, hw⟩ := d.vertexGraph.componentPartition.part_surjOn C.2
  have howner : ((ExternalInsertion.vertexEquiv π heven σ) S w).1 = B := by
    apply Subtype.ext
    rw [← (ExternalInsertion.vertexPartition_part_toLeft π heven σ) S w, ← hpart, hw]
    exact hB
  rw [← hw, hpart, (ExternalInsertion.mem_vertexPartition_part π heven σ), howner, eq_comm]

/-- The actual interaction sector is the fiber belonging to the component's
external block. This statement needs no choice of an external anchor. -/
theorem ExternalInsertion.componentInteractionSector_eq
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = (ExternalInsertion.vertexPartition π heven σ) S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1) :
    interactionSector C.1 = (ExternalInsertion.interactionBlock σ) S B := by
  classical
  unfold ExternalInsertion.interactionBlock
  apply interactionSector_eq_filter
  intro v
  rw [(ExternalInsertion.mem_component_iff_vertexOwner π heven σ) S d hpart C B hB,
    (ExternalInsertion.vertexEquiv_interaction π heven σ)]
  rfl

/-- The prescribed full partition already rules out vacuum components. -/
theorem ExternalInsertion.hasNoVacuumComponent_of_partition_eq
    (S : Finset (Fin N)) (G : SimpleGraph (ExternalInsertionVertex E S))
    (hpart : G.componentPartition = ExternalInsertion.vertexPartition π heven σ S) :
    HasNoVacuumComponent G := by
  apply (hasNoVacuumComponent_iff_forall_component_meetsExternal G).2
  intro C
  obtain ⟨v, _, hv⟩ := G.componentPartition.part_surjOn C.2
  have hleft : C.1.toLeft = ((ExternalInsertion.vertexEquiv π heven σ S v).1 :
      Finset (Fin (2 * E))) := by
    rw [← hv, hpart, ExternalInsertion.vertexPartition_part_toLeft π heven σ]
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
    (π.ne_bot (ExternalInsertion.vertexEquiv π heven σ S v).1.2)
  refine ⟨e, Finset.mem_toLeft.mp ?_⟩
  rw [hleft]
  exact he

/-- Independent block assembly is **injective on the complete labelled
diagram data**: all local external labels, interaction labels and pairing
partners can be recovered from the assembled diagram.

This is the essential inverse-information statement for arbitrary external
partitions, separate from the remaining proof that connected local diagrams
produce exactly the prescribed graph component partition. -/
private theorem ExternalInsertion.assembleDiagram_injective
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N)) :
    Function.Injective (ExternalInsertion.assembleDiagram (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) π heven σ S) := by
  intro F G h
  funext B
  apply ExternalInsertionDiagram.ext
  · funext e
    simpa only [(ExternalInsertion.assembleDiagram_externalLabel π heven σ)] using
      congrArg (fun d => d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, e⟩)) h
  · funext v
    simpa only [(ExternalInsertion.assembleDiagram_vertexLabel π heven σ)] using
      congrArg (fun d => d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm ⟨B, v⟩)) h
  · have hp := congrArg ExternalInsertionDiagram.pairing h
    simp only [ExternalInsertion.assembleDiagram_pairing] at hp
    exact congrFun (PairingOn.sigmaCongrRight_injective
      ((PairingOn.transportEquiv (ExternalInsertion.legEquiv π heven σ S)).injective hp)) B

/-- The assembled diagram has prescribed external field labels exactly
when every local block carries the induced increasing-order restriction
of those labels. No relative ordering of the numerical times is used. -/
theorem ExternalInsertion.assembleDiagram_externalLabel_eq_iff
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N ((ExternalInsertion.interactionBlock σ) S B))
    (labels : Fin (2 * E) → ExternalLabel) :
    ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel = labels ↔
      ∀ B : π.parts,
        (F B).externalLabel =
          Finset.restrictEvenOrder labels B.1 (heven B) := by
  change ((ExternalInsertion.assembleDiagram π heven σ) S F).externalLabel = labels ↔
    ∀ B : π.parts, (F B).externalLabel =
      fun i => labels ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
  constructor
  · intro h B
    funext i
    rw [← (ExternalInsertion.assembleDiagram_externalLabel π heven σ) S F B i]
    exact congrFun h ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩)
  · intro h
    funext e
    obtain ⟨⟨B, i⟩, rfl⟩ := (ExternalInsertion.sourceEquiv π heven).symm.surjective e
    rw [(ExternalInsertion.assembleDiagram_externalLabel π heven σ)]
    exact congrFun (h B) i

/-- A component's increasing external coordinates agree with its prescribed block. -/
theorem ExternalInsertion.componentExternalFamily_eq
    {ExternalLabel InternalLabel Value : Type*} (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1) (f : Fin (2 * E) → Value)
    (i : Fin (2 * (B.1.card / 2))) :
    f ((C.1.toLeft.evenOrderIso (d.externalSector_card_even C))
      ((finCongr (congrArg (fun t : Finset (Fin (2 * E)) => 2 * (t.card / 2)) hB)).symm i)).1 =
      f ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩) :=
  (Finset.restrictEvenOrder_eq_of_eq f (d.externalSector_card_even C)
    (heven B) hB i).trans
    (congrArg f ((ExternalInsertion.sourceEquiv_symm_apply π heven) B i).symm)

/-- The component pairing agrees with the local pairing in canonical block coordinates. -/
theorem ExternalInsertion.restrictComponent_pairing_transport_eq
    {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hpart : d.vertexGraph.componentPartition = ExternalInsertion.vertexPartition π heven σ S)
    (C : d.vertexGraph.componentPartition.parts) (B : π.parts)
    (hB : C.1.toLeft = B.1)
    (P : Pairing (2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2))
    (hcards : 2 * (interactionSector C.1).card + d.externalPairCount C =
      2 * ((ExternalInsertion.interactionBlock σ) S B).card + B.1.card / 2)
    (hpartner : ∀ i, d.pairing.partner ((ExternalInsertion.legEquiv π heven σ S).symm ⟨B, i⟩) =
      (ExternalInsertion.legEquiv π heven σ S).symm ⟨B, P.partner i⟩) :
    (d.restrictComponent C).pairing.transport
      (finCongr (congrArg (fun k : ℕ => 2 * k) hcards)).symm = P := by
  classical
  let k := finCongr (congrArg (fun k : ℕ => 2 * k) hcards)
  have hm : StrictMono (fun i => d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩) :=
    (d.componentLegShuffle.strictMono C).comp (fun _ _ hij => hij)
  have hleg (i : Fin (2 * (2 * (ExternalInsertion.interactionBlock σ S B).card + B.1.card / 2))) :
      d.componentLegShuffle.slotEquiv ⟨C, k.symm i⟩ =
        (ExternalInsertion.legEquiv π heven σ S).symm ⟨B, i⟩ := by
    have hmem (i : Fin (2 * (2 * S.card + E))) :
        (FiniteIndex.singletonBlockVertex (r := 2)) i ∈ C.1 ↔ ((ExternalInsertion.legEquiv π heven σ) S i).1 = B := by
      rw [(ExternalInsertion.mem_component_iff_vertexOwner π heven σ) S d hpart C B hB,
        (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ)]
    apply congrFun (StrictMono.eq_of_fin_range_subset hm
      (ExternalInsertion.blockLegEmbedding_strictMono π heven σ S B) ?_) i
    intro j
    let l := (ExternalInsertion.legEquiv π heven σ S).symm ⟨B, j⟩
    have hl : (FiniteIndex.singletonBlockVertex (r := 2)) l ∈ C.1 := (hmem l).2 (by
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
abbrev ExternalInsertion.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*} :=
  ∀ B : π.parts,
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        ((ExternalInsertion.interactionBlock σ) (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
noncomputable def ExternalInsertion.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ExternalInsertion.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π σ ≃
      {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition = ExternalInsertion.vertexPartition π heven σ Finset.univ} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ExternalInsertion.assembleDiagram π heven σ S (fun B => (F B).1),
      ExternalInsertion.componentPartition_assembleDiagram π heven σ S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (F B).1) =
          (ExternalInsertion.assembleDiagram π heven σ) S (fun B => (G B).1) :=
      congrArg Subtype.val h
    have hf := (ExternalInsertion.assembleDiagram_injective π heven σ) S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨d, hlayout⟩
    let e := ExternalInsertion.legEquiv π heven σ S
    let P := d.pairing.transport e.symm
    have howner (p : Fin (2 * (2 * S.card + E))) :
        (e (d.pairing.partner p)).1 = (e p).1 := by
      have hm : (FiniteIndex.singletonBlockVertex (r := 2)) (d.pairing.partner p) ∈
          d.vertexGraph.componentPartition.part ((FiniteIndex.singletonBlockVertex (r := 2)) p) :=
        (d.vertexGraph.mem_componentBlock _ _).2 (by
          rw [d.vertexGraph_eq_ordered]
          exact d.pairing.vertexGraph_reachable_partner _ p)
      rw [hlayout, ExternalInsertion.mem_vertexPartition_part π heven σ,
        ExternalInsertion.vertexEquiv_vertexOfLeg, ExternalInsertion.vertexEquiv_vertexOfLeg] at hm
      exact hm.symm
    have hP (p : _) : (P.partner p).1 = p.1 := by
      change (e (d.pairing.partner (e.symm p))).1 = p.1
      rw [howner, Equiv.apply_symm_apply]
    let F (B : π.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          (ExternalInsertion.interactionBlock σ S B) :=
      ExternalInsertionDiagram.ofData
        (fun i => d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm ⟨B, i⟩))
        (fun v => d.vertexLabel ((ExternalInsertion.interactionEquiv σ S).symm ⟨B, v⟩))
        (P.sigmaFiberPairing hP B)
    have hRound : (ExternalInsertion.assembleDiagram π heven σ) S F = d := by
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel ((ExternalInsertion.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ExternalInsertion.interactionEquiv σ) S).symm_apply_apply v)
      · simp only [ExternalInsertion.assembleDiagram_pairing, F, ExternalInsertionDiagram.ofData_pairing]
        rw [PairingOn.sigmaCongrRight_sigmaFiberPairing]
        exact d.pairing.transport_symm_transport e.symm
    refine ⟨fun B => ⟨F B, ?_⟩, Subtype.ext hRound⟩
    rw [ExternalInsertionDiagram.vertexGraph_eq_ordered]
    apply PairingOn.vertexGraph_sigmaCongrRight_transport_preconnected
      (fun C => (F C).pairing) e (ExternalInsertion.vertexEquiv π heven σ S)
      (FiniteIndex.singletonBlockVertex (r := 2)) (fun _ => (FiniteIndex.singletonBlockVertex (r := 2)))
      (ExternalInsertion.vertexEquiv_vertexOfLeg π heven σ S) ?_ B
    intro u v huv
    have hr : d.vertexGraph.Reachable u v := by
      apply (d.vertexGraph.mem_componentBlock v u).1
      change u ∈ d.vertexGraph.componentPartition.part v
      rw [hlayout, ExternalInsertion.mem_vertexPartition_part π heven σ]
      exact huv.symm
    rw [← hRound] at hr
    rw [ExternalInsertionDiagram.vertexGraph_eq_ordered] at hr
    rw [ExternalInsertion.assembleDiagram_pairing] at hr
    exact hr

end

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ExternalInsertion.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        ExternalInsertion.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π data.2 := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.1.1.vertexGraph d.1.2).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [d.2]))
  have hproj (d : P) (C : d.1.1.vertexGraph.componentPartition.parts) :
      ((reindex d C : π.parts) : Finset (Fin (2 * E))) = C.1.toLeft :=
    vacuumFreeComponentsEquivExternalBlocks_apply d.1.1.vertexGraph d.1.2 C
  let component (d : P) (v : ExternalInsertionVertex E S) :
      d.1.1.vertexGraph.componentPartition.parts :=
    ⟨d.1.1.vertexGraph.componentBlock v,
      d.1.1.vertexGraph.componentBlock_mem_componentPartition v⟩
  let owner (d : P) (v : Fin N) : π.parts :=
    reindex d (component d (Sum.inr ⟨v, Finset.mem_univ v⟩))
  let zOf (d : P) := e (owner d)
  let fiberEquiv (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) :
      {d : P // zOf d = z} ≃
        {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
          d.vertexGraph.componentPartition = ExternalInsertion.vertexPartition π heven z.2 S} :=
    { toFun := fun d => ⟨d.1.1.1, by
        let p := d.1
        have ho : owner p = (fun i => (z.2.slotEquiv.symm i).1) := by
          have h := congrArg e.symm d.2
          rw [show zOf d.1 = e (owner p) from rfl, e.symm_apply_apply] at h
          exact h
        have hv (v : ExternalInsertionVertex E S) :
            ((ExternalInsertion.vertexEquiv π heven z.2) S v).1 = reindex p (component p v) := by
          cases v with
          | inl i =>
            apply Subtype.ext
            rw [(ExternalInsertion.vertexEquiv_external π heven z.2), (ExternalInsertion.sourceEquiv_fst π heven), hproj]
            change π.part i = (p.1.1.vertexGraph.componentBlock (Sum.inl i)).toLeft
            rw [← externalComponentPartition_part_eq_toLeft_componentBlock, p.2]
          | inr i =>
            change (z.2.slotEquiv.symm i.1).1 = owner p i.1
            exact (congrFun ho i.1).symm
        apply Finpartition.eq_of_part_eq_on
        intro v _
        ext w
        change w ∈ p.1.1.vertexGraph.componentBlock v ↔
          w ∈ ((ExternalInsertion.vertexPartition π heven z.2) S).part v
        rw [p.1.1.vertexGraph.mem_componentBlock,
          p.1.1.vertexGraph.reachable_comm,
          ← p.1.1.vertexGraph.componentBlock_eq_iff_reachable,
          (ExternalInsertion.mem_vertexPartition_part π heven z.2), hv v, hv w]
        exact ⟨fun h => congrArg (reindex p) (Subtype.ext h),
          fun h => congrArg Subtype.val ((reindex p).injective h)⟩⟩
      invFun := fun v => by
        have hp := ExternalInsertion.externalComponentPartition_eq π heven z.2 S v.1.vertexGraph v.2
        let p : P := ⟨⟨v.1, ExternalInsertion.hasNoVacuumComponent_of_partition_eq π heven z.2 S v.1.vertexGraph v.2⟩, hp⟩
        have ho : owner p = (fun i => (z.2.slotEquiv.symm i).1) := by
          funext i
          apply Subtype.ext
          change ((reindex p (component p (Sum.inr ⟨i, Finset.mem_univ i⟩))) :
            Finset (Fin (2 * E))) = _
          rw [hproj]
          change (v.1.vertexGraph.componentPartition.part
            (Sum.inr ⟨i, Finset.mem_univ i⟩)).toLeft = _
          rw [v.2, (ExternalInsertion.vertexPartition_part_toLeft π heven z.2), (ExternalInsertion.vertexEquiv_interaction π heven z.2)]
          rfl
        refine ⟨p, ?_⟩
        apply e.symm.injective
        change e.symm (e (owner p)) = e.symm z
        rw [e.symm_apply_apply]
        exact ho
      left_inv := fun d => Subtype.ext (Subtype.ext rfl)
      right_inv := fun v => Subtype.ext rfl }
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      (ExternalInsertion.connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm)

end Common
end SecondQuantization
