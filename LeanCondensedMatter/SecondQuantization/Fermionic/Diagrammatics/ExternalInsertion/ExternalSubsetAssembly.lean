import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSourceSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.InteractionPictureVertexDyson
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentIntegral
import Mathlib.Data.Fintype.EquivFin
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction

set_option linter.style.header false

/-!
# External-subset component assembly and Dyson block identities

Identify the canonical increasing order of external field subsets with the
source labels and times of connected components. Compare assembled blocks
with their physical component restrictions and transport signed Dyson
shuffle-orbit amplitudes before passing to fixed-label diagram sums.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

/-- Canonical increasing reindexing of an even external subset, whose local
fermion field count is twice its pair count. -/
noncomputable def evenExternalSubsetOrderIso
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    Fin (2 * (S.card / 2)) ≃o ↥S :=
  S.orderIsoOfFin (Nat.two_mul_div_two_of_even heven).symm

/-- Ordered external field labels restricted to an even subset. -/
noncomputable def evenExternalSubsetLabels
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    Fin (2 * (S.card / 2)) → ExternalFieldLabel Mode :=
  fun i => labels (evenExternalSubsetOrderIso S heven i).1

/-- Ordered insertion times restricted to an even subset. -/
noncomputable def evenExternalSubsetTimes
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    Fin (2 * (S.card / 2)) → ℝ :=
  fun i => times (evenExternalSubsetOrderIso S heven i).1

/-- The integrated Dyson amplitude of an *actual physical connected
component*, with its original source times, is exactly the integrated
Dyson amplitude of the independently supplied connected Wick block
after its canonical increasing interaction-slot standardization.

In particular this establishes the concrete free-Gibbs contraction-kernel
compatibility by equality of the complete timed Wick data. It neither
exchanges fermionic pair endpoints nor assumes that one ordered simplex
integral factors before summing over component shuffles. -/
theorem ExternalInsertionBlockLayout.assembleConnectedBlocks_componentDysonAmplitude_eq_local
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (e : Fin (2 * E)) :
    let d : ExternalInsertionWickDiagram Mode E n :=
      layout.assembleDiagram (Finset.univ : Finset (Fin n)) F
    let C : d.vertexGraph.componentPartition.parts :=
      ⟨d.vertexGraph.componentBlock (Sum.inl e),
        d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
    ExternalInsertionWickDiagram.dysonAmplitude (d.componentOrderedDiagram C) ε β g
        (d.componentExternalTime externalTime C) =
      ExternalInsertionWickDiagram.dysonAmplitude
        ((F (layout.sourceEquiv e).1).slotCongr
          (Combinatorics.standardSlotEquiv
            (layout.interactionBlock (Finset.univ : Finset (Fin n))
              (layout.sourceEquiv e).1))) ε β g
        (fun i => externalTime
          (layout.sourceEquiv.symm ⟨(layout.sourceEquiv e).1, i⟩)) := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let B := (layout.sourceEquiv e).1
  let d : ExternalInsertionWickDiagram Mode E n := layout.assembleDiagram S F
  let C : d.vertexGraph.componentPartition.parts :=
    ⟨d.vertexGraph.componentBlock (Sum.inl e),
      d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩
  let T := interactionSector (C : Finset (ExternalInsertionVertex E S))
  have hsector : T = layout.interactionBlock S B :=
    layout.assembleDiagram_componentInteractionSector_external S F hconnected e
  have hcount : d.externalPairCount C = B.1.card / 2 :=
    layout.assembleDiagram_componentExternalPairCount_external S F hconnected e
  have hphysical : HEq (d.restrictComponent C) (F B) :=
    ExternalInsertionBlockLayout.assembleDiagram_restrictComponent_heq_local
      layout S F hconnected e
  have hordered : HEq (d.componentOrderedDiagram C)
      ((F B).slotCongr (Combinatorics.standardSlotEquiv
        (layout.interactionBlock S B))) :=
    ExternalInsertionDiagram.standardSlotCongr_heq
      hcount hsector (d.restrictComponent C) (F B) hphysical
  have htimes : HEq (d.componentExternalTime externalTime C)
      (fun i : Fin (2 * (B.1.card / 2)) =>
        externalTime (layout.sourceEquiv.symm ⟨B, i⟩)) :=
    layout.assembleDiagram_componentExternalFamily_heq S F hconnected e externalTime
  congr 1
  exact congrArg Finset.card hsector

/-- The complete physical component-shuffle orbit of assembled connected
Wick blocks equals the source-partition Koszul sign times the product of
independent local Dyson amplitudes at canonically restricted subset times.

Each local factor retains its actual labels, oriented pairing, and increasing
interaction-slot order. Only the complete shuffle sum factors, not an
individual ordered-simplex integral. -/
theorem ExternalInsertionBlockLayout.assembleConnectedBlocks_signedDysonShuffleOrbit_eq_subsetTimes
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B))
    (hconnected : ∀ B, (F B).vertexGraph.Preconnected)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    let d : ExternalInsertionWickDiagram Mode E n :=
      layout.assembleDiagram (Finset.univ : Finset (Fin n)) F
    (∑ shuffle : d.ComponentInteractionOrderShuffle,
      d.orderedDysonAmplitude ε β g externalTime
        (d.assembleInteractionOrder d.canonicalComponentInteractionOrders shuffle)) =
      externalPartitionSourceSign layout.partition *
        ∏ B : layout.partition.parts,
          ExternalInsertionWickDiagram.dysonAmplitude
            ((F B).slotCongr (Combinatorics.standardSlotEquiv
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
            ε β g (evenExternalSubsetTimes externalTime
              (B : Finset (Fin (2 * E))) (layout.evenBlocks B)) := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let d : ExternalInsertionWickDiagram Mode E n := layout.assembleDiagram S F
  have hVac : HasNoVacuumComponent d.vertexGraph :=
    layout.hasNoVacuumComponent_assembleDiagram S F hconnected
  have hpart : externalComponentPartition d.vertexGraph = layout.partition :=
    layout.externalComponentPartition_assembleDiagram S F hconnected
  let partsEquiv :
      (externalComponentPartition d.vertexGraph).parts ≃ layout.partition.parts :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => by simp only [Equiv.refl_apply, hpart])
  let reindex : d.vertexGraph.componentPartition.parts ≃ layout.partition.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans partsEquiv
  have hblock (C : d.vertexGraph.componentPartition.parts) :
      (reindex C : Finset (Fin (2 * E))) =
        (C.1 : Finset (ExternalInsertionVertex E S)).toLeft :=
    vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac C
  have hlocal (B : layout.partition.parts) :
      ExternalInsertionWickDiagram.dysonAmplitude
          (d.componentOrderedDiagram (reindex.symm B)) ε β g
          (d.componentExternalTime externalTime (reindex.symm B)) =
        ExternalInsertionWickDiagram.dysonAmplitude
          ((F B).slotCongr (Combinatorics.standardSlotEquiv
            (layout.interactionBlock S B)))
          ε β g (fun i => externalTime (layout.sourceEquiv.symm ⟨B, i⟩)) := by
    obtain ⟨e, -, he⟩ := layout.partition.part_surjOn B.2
    have hsource : (layout.sourceEquiv e).1 = B :=
      Subtype.ext ((layout.sourceEquiv_fst e).trans he)
    have hC :
        reindex.symm B =
          ⟨d.vertexGraph.componentBlock (Sum.inl e),
            d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩ := by
      apply reindex.injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, hblock]
      exact (congrArg Subtype.val hsource.symm).trans
        (layout.assembleDiagram_componentExternalSector_external S F hconnected e).symm
    rw [hC]
    have h := ExternalInsertionBlockLayout.assembleConnectedBlocks_componentDysonAmplitude_eq_local
      layout F hconnected ε β g externalTime e
    rw [hsource] at h
    simpa only [d, S] using h
  have horbit := ExternalInsertionBlockLayout.assembleConnectedBlocks_signedDysonShuffleOrbit
    layout F hconnected ε β g externalTime
  exact horbit.trans
    (congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
      ((Equiv.prod_comp reindex.symm
        (fun C : d.vertexGraph.componentPartition.parts =>
          ExternalInsertionWickDiagram.dysonAmplitude
            (d.componentOrderedDiagram C) ε β g
            (d.componentExternalTime externalTime C))).symm.trans
        (Finset.prod_congr rfl (fun B _ => hlocal B))))

open Classical in
/-- Canonically standardizing the interaction vertices of one connected
external-source block reindexes the *entire finite local Wick diagram sum*,
including its prescribed external field labels and actual integrated
Dyson amplitudes. Consequently a local sum depends only on the block's
interaction-vertex cardinality, not its ambient owner subset. -/
theorem ExternalInsertionBlockLayout.sum_preconnectedDysonBlock_eq_standardized
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (B : layout.partition.parts)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    (∑ d : {d : ExternalInsertionDiagram
        (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) //
        d.vertexGraph.Preconnected},
      if d.1.externalLabel =
          evenExternalSubsetLabels labels (B : Finset (Fin (2 * E)))
            (layout.evenBlocks B) then
        ExternalInsertionWickDiagram.dysonAmplitude
          (d.1.slotCongr (Combinatorics.standardSlotEquiv
            (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
          ε β g (evenExternalSubsetTimes times
            (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
      else 0) =
      ∑ d : {d : ExternalInsertionWickDiagram Mode
          ((B : Finset (Fin (2 * E))).card / 2)
          (layout.interactionBlock (Finset.univ : Finset (Fin n)) B).card //
          d.vertexGraph.Preconnected},
        if d.1.externalLabel =
            evenExternalSubsetLabels labels (B : Finset (Fin (2 * E)))
              (layout.evenBlocks B) then
          d.1.dysonAmplitude ε β g
            (evenExternalSubsetTimes times
              (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
        else 0 := by
  classical
  let T := layout.interactionBlock (Finset.univ : Finset (Fin n)) B
  let φ := ExternalInsertionDiagram.preconnectedSlotCongrEquiv
    (E := (B : Finset (Fin (2 * E))).card / 2)
    (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode)
    (Combinatorics.standardSlotEquiv T)
  exact Fintype.sum_equiv φ _ _ (fun _ => rfl)

open Classical in
/-- For one physical external-component layout, the complete integrated
interaction-shuffle orbit summed over independent connected Wick
families equals the signed product of *standardized consecutive-slot*
local Dyson sums indexed by their blockwise interaction cardinalities.
The equality concerns the full shuffle orbit, not an individual canonical
Dyson integral. -/
theorem ExternalInsertionBlockLayout.sum_signedDysonShuffleOrbits_eq_prod_standardized
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    (∑ F : layout.ConnectedBlockFamily
        (ExternalLabel := ExternalFieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ∀ B : layout.partition.parts,
          (F.1 B).externalLabel =
            evenExternalSubsetLabels labels (B : Finset (Fin (2 * E)))
              (layout.evenBlocks B) then
        let d : ExternalInsertionWickDiagram Mode E n :=
          layout.assembleDiagram (Finset.univ : Finset (Fin n)) F.1
        ∑ shuffle : d.ComponentInteractionOrderShuffle,
          d.orderedDysonAmplitude ε β g times
            (d.assembleInteractionOrder d.canonicalComponentInteractionOrders shuffle)
      else 0) =
      externalPartitionSourceSign layout.partition *
        ∏ B : layout.partition.parts,
          ∑ d : {d : ExternalInsertionWickDiagram Mode
              ((B : Finset (Fin (2 * E))).card / 2)
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B).card //
              d.vertexGraph.Preconnected},
            if d.1.externalLabel =
                evenExternalSubsetLabels labels (B : Finset (Fin (2 * E)))
                  (layout.evenBlocks B) then
              d.1.dysonAmplitude ε β g
                (evenExternalSubsetTimes times
                  (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
            else 0 := by
  classical
  let condition : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) → Prop :=
    fun B d => d.externalLabel =
      evenExternalSubsetLabels labels (B : Finset (Fin (2 * E)))
        (layout.evenBlocks B)
  let weight : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) → ℂ :=
    fun B d =>
      ExternalInsertionWickDiagram.dysonAmplitude
        (d.slotCongr (Combinatorics.standardSlotEquiv
          (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
        ε β g (evenExternalSubsetTimes times
          (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
  calc
    _ = externalPartitionSourceSign layout.partition *
        ∑ F : layout.ConnectedBlockFamily
          (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
          if ∀ B, condition B (F.1 B) then
            ∏ B, weight B (F.1 B)
          else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      simpa only [condition, weight, mul_ite, mul_zero] using
        (if_congr Iff.rfl
          (ExternalInsertionBlockLayout.assembleConnectedBlocks_signedDysonShuffleOrbit_eq_subsetTimes
            layout F.1 F.2 ε β g times) rfl)
    _ = externalPartitionSourceSign layout.partition *
        ∏ B : layout.partition.parts,
          ∑ d : {d : ExternalInsertionDiagram
              (ExternalFieldLabel Mode) (QuarticVertexLabel Mode)
              ((B : Finset (Fin (2 * E))).card / 2) n
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) //
                d.vertexGraph.Preconnected},
            if condition B d.1 then weight B d.1 else 0 := by
      simpa only [condition, weight] using
        (congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
          (layout.sum_connectedBlockFamilies_prod_if condition weight))
    _ = _ := by
      congr 1
      exact Finset.prod_congr rfl (fun B _ =>
        ExternalInsertionBlockLayout.sum_preconnectedDysonBlock_eq_standardized
          layout B ε β g labels times)



open Classical in
/-- Phase 5A: the genuine physical Dyson coefficient in one fixed external
component partition and fixed interaction-size vector equals the signed
product of independent, standardized connected-block Dyson sums.

Every ordered-simplex contribution is integrated at its actual transported
global order. Only the complete finite owner-shuffle orbit is factorized;
no pointwise permutation-invariance or extraneous shuffle factorial is used. -/
theorem ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_signedProduct
    {n : ℕ}
    (anchor : Fin (2 * E))
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ}
    (σ : Combinatorics.FamilySlotShuffleTo size n)
    (labels : Fin (2 * E) → ExternalFieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (times : Fin (2 * E) → ℝ) :
    (∑ d : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
          HasNoVacuumComponent d.vertexGraph} //
          externalComponentPartition d.1.vertexGraph = π} //
        ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
          (E := E) (N := n) (ExternalLabel := ExternalFieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size},
       if d.1.1.1.externalLabel = labels then
         d.1.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ d : {d : ExternalInsertionWickDiagram Mode
              ((B : Finset (Fin (2 * E))).card / 2) (size B) //
              d.vertexGraph.Preconnected},
            if d.1.externalLabel =
                evenExternalSubsetLabels labels (B : Finset (Fin (2 * E))) (heven B)
            then d.1.dysonAmplitude ε β g
              (evenExternalSubsetTimes times
                (B : Finset (Fin (2 * E))) (heven B))
            else 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let layout : ExternalInsertionBlockLayout E n :=
    ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ
  let e := ExternalInsertionBlockLayout.ofFamilyShuffleFixedSizeStandardizedFamilyEquiv
    (ExternalLabel := ExternalFieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) π heven σ
  let assembled : layout.ConnectedBlockFamily
      (ExternalLabel := ExternalFieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) →
        ExternalInsertionWickDiagram Mode E n :=
    fun F => layout.assembleDiagram S F.1
  let order : Combinatorics.FamilySlotShuffleTo size n → QuarticVertexOrder S :=
    fun τ => (S.orderIsoOfFin rfl).toEquiv.trans
      (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm
  have hsource (B : π.parts) :
      (fun i : Fin (2 * ((B : Finset (Fin (2 * E))).card / 2)) =>
        labels (layout.sourceEquiv.symm ⟨B, i⟩)) =
        evenExternalSubsetLabels labels (B : Finset (Fin (2 * E))) (heven B) := by
    funext i
    exact congrArg labels (layout.sourceEquiv_symm_apply B i)
  have hlabels (F : layout.ConnectedBlockFamily
      (ExternalLabel := ExternalFieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode)) :
      (assembled F).externalLabel = labels ↔
        ∀ B : π.parts, (F.1 B).externalLabel =
          evenExternalSubsetLabels labels (B : Finset (Fin (2 * E))) (heven B) := by
    change (layout.assembleDiagram S F.1).externalLabel = labels ↔ _
    rw [layout.assembleDiagram_externalLabel_eq_iff S F.1 labels]
    constructor
    · intro h B
      rw [← hsource B]
      exact h B
    · intro h B
      rw [hsource B]
      exact h B
  have hOrbit (F : layout.ConnectedBlockFamily
      (ExternalLabel := ExternalFieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode)) :
      (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        (assembled F).orderedDysonAmplitude ε β g times (order τ)) =
      ∑ shuffle : (assembled F).ComponentInteractionOrderShuffle,
        (assembled F).orderedDysonAmplitude ε β g times
          ((assembled F).assembleInteractionOrder
            (assembled F).canonicalComponentInteractionOrders shuffle) := by
    let d : ExternalInsertionWickDiagram Mode E n := assembled F
    let eOwner := ExternalInsertionBlockLayout.ofFamilyShuffleOwnerShuffleEquiv
      π heven σ
    let w : Combinatorics.FamilySlotShuffleTo
        (fun B : π.parts => (layout.interactionBlock S B).card) S.card → ℂ :=
      fun ρ => d.orderedDysonAmplitude ε β g times
        ((layout.interactionAssignmentShuffle.ambientRelabel ρ).symm.trans
          (S.orderIsoOfFin rfl).toEquiv)
    calc
      _ = ∑ ρ, w ρ := by
        refine Fintype.sum_equiv eOwner _ _ ?_
        intro τ
        exact congrArg (d.orderedDysonAmplitude ε β g times)
          (ExternalInsertionBlockLayout.ofFamilyShuffle_ownerOrderedDysonOrder
            π heven σ τ).symm
      _ = _ := by
        let hVac : HasNoVacuumComponent d.vertexGraph :=
          layout.hasNoVacuumComponent_assembleDiagram S F.1 F.2
        have hLayout : d.externalBlockLayout hVac anchor = layout :=
          layout.externalBlockLayout_assembleDiagram_eq F.1 F.2 anchor
        have horbit :=
          d.sum_physicalOwnerShuffle_orderedDysonAmplitude_eq_componentOrbit
            hVac anchor ε β g times
        rw [hLayout] at horbit
        exact horbit
  have hPhysical :=
    ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_standardizedOrbit
      anchor π heven σ labels ε β hβ g times
  calc
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ Q : (∀ B : π.parts,
            {d : ExternalInsertionWickDiagram Mode
                ((B : Finset (Fin (2 * E))).card / 2) (size B) //
              d.vertexGraph.Preconnected}),
            if (assembled (e.symm Q)).externalLabel = labels then
              (assembled (e.symm Q)).orderedDysonAmplitude ε β g times (order τ)
            else 0 := by
          simpa only [assembled, e, order, S, layout] using hPhysical
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ F : layout.ConnectedBlockFamily
              (ExternalLabel := ExternalFieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode),
            if (assembled F).externalLabel = labels then
              (assembled F).orderedDysonAmplitude ε β g times (order τ)
            else 0 := by
          apply Finset.sum_congr rfl
          intro τ _
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = ∑ F : layout.ConnectedBlockFamily
            (ExternalLabel := ExternalFieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if (assembled F).externalLabel = labels then
            ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
              (assembled F).orderedDysonAmplitude ε β g times (order τ)
          else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro F _
          by_cases h : (assembled F).externalLabel = labels <;> simp [h]
    _ = ∑ F : layout.ConnectedBlockFamily
            (ExternalLabel := ExternalFieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if ∀ B : π.parts,
              (F.1 B).externalLabel =
                evenExternalSubsetLabels labels (B : Finset (Fin (2 * E))) (heven B) then
            let d := assembled F
            ∑ shuffle : d.ComponentInteractionOrderShuffle,
              d.orderedDysonAmplitude ε β g times
                (d.assembleInteractionOrder d.canonicalComponentInteractionOrders shuffle)
          else 0 := by
          apply Finset.sum_congr rfl
          intro F _
          exact if_congr (hlabels F) (hOrbit F) rfl
    _ = externalPartitionSourceSign π *
          ∏ B : π.parts,
            ∑ d : {d : ExternalInsertionWickDiagram Mode
                ((B : Finset (Fin (2 * E))).card / 2)
                (layout.interactionBlock S B).card //
                d.vertexGraph.Preconnected},
              if d.1.externalLabel =
                  evenExternalSubsetLabels labels (B : Finset (Fin (2 * E))) (heven B)
              then d.1.dysonAmplitude ε β g
                (evenExternalSubsetTimes times
                  (B : Finset (Fin (2 * E))) (heven B))
              else 0 := by
          exact ExternalInsertionBlockLayout.sum_signedDysonShuffleOrbits_eq_prod_standardized
            layout ε β g labels times
    _ = _ := by
          apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
          apply Finset.prod_congr rfl
          intro B _
          rw [ExternalInsertionBlockLayout.ofFamilyShuffle_interactionBlock_card
            π heven σ B]

end Fermionic
end SecondQuantization
