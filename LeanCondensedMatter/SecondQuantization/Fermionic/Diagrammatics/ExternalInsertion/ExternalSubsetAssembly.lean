import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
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

-- Transport the indexed arguments before evaluating the amplitude.
private theorem dysonAmplitude_eq_of_heq {p q m k : ℕ}
    (d₁ : ExternalInsertionWickDiagram Mode p m)
    (d₂ : ExternalInsertionWickDiagram Mode q k)
    (t₁ : Fin (2 * p) → ℝ) (t₂ : Fin (2 * q) → ℝ)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (hp : p = q) (hm : m = k) (hd : HEq d₁ d₂) (ht : HEq t₁ t₂) :
    d₁.dysonAmplitude ε β g t₁ = d₂.dysonAmplitude ε β g t₂ := by
  subst q
  subst k
  rw [eq_of_heq hd, eq_of_heq ht]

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
      ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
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
  exact dysonAmplitude_eq_of_heq
    (d.componentOrderedDiagram C)
    ((F B).slotCongr (Combinatorics.standardSlotEquiv
      (layout.interactionBlock S B)))
    (d.componentExternalTime externalTime C)
    (fun i => externalTime (layout.sourceEquiv.symm ⟨B, i⟩))
    ε β g hcount (congrArg Finset.card hsector) hordered htimes

/-- The complete physical component-shuffle orbit of assembled connected
Wick blocks equals the source-partition Koszul sign times the product of
independent local Dyson amplitudes at canonically restricted subset times.

Each local factor retains its actual labels, oriented pairing, and increasing
interaction-slot order. Only the complete shuffle sum factors, not an
individual ordered-simplex integral. -/
theorem ExternalInsertionBlockLayout.assembleConnectedBlocks_signedDysonShuffleOrbit_eq_subsetTimes
    {n : ℕ} (layout : ExternalInsertionBlockLayout E n)
    (F : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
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
            ε β g (Finset.restrictEvenOrder externalTime
              (B : Finset (Fin (2 * E))) (layout.evenBlocks B)) := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let d : ExternalInsertionWickDiagram Mode E n := layout.assembleDiagram S F
  have hVac : HasNoVacuumComponent d.vertexGraph :=
    layout.hasNoVacuumComponent_assembleDiagram S F hconnected
  have hpart : externalComponentPartition d.vertexGraph = layout.partition :=
    layout.externalComponentPartition_assembleDiagram S F hconnected
  let reindex : d.vertexGraph.componentPartition.parts ≃ layout.partition.parts :=
    (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [hpart]))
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
  let blockOrder := Fintype.equivFin d.vertexGraph.componentPartition.parts
  have horbit :=
    d.sum_componentInteractionOrderShuffle_orderedDysonAmplitude_eq_mul_prod_orderedIntegrals
      ε β g externalTime blockOrder d.canonicalComponentInteractionOrders
  simp only [Equiv.symm_apply_apply] at horbit
  have horbit' : _ =
      componentExternalOrderSign d blockOrder *
        ∏ B : d.vertexGraph.componentPartition.parts,
          ExternalInsertionWickDiagram.dysonAmplitude (d.componentOrderedDiagram B) ε β g
            (d.componentExternalTime externalTime B) :=
    horbit.trans (by
      apply congrArg (fun z : ℂ => componentExternalOrderSign d blockOrder * z)
      apply Finset.prod_congr rfl
      intro B _
      exact ExternalInsertionWickDiagram.orderedSimplexIntegral_dysonFixedTimeAmplitude
        (d.componentOrderedDiagram B) ε β g (d.componentExternalTime externalTime B))
  rw [← externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree d hVac blockOrder,
    hpart] at horbit'
  exact horbit'.trans
    (congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
      ((Equiv.prod_comp reindex.symm
        (fun C : d.vertexGraph.componentPartition.parts =>
          ExternalInsertionWickDiagram.dysonAmplitude
            (d.componentOrderedDiagram C) ε β g
            (d.componentExternalTime externalTime C))).symm.trans
        (Finset.prod_congr rfl (fun B _ => hlocal B))))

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
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    (∑ F : layout.ConnectedBlockFamily
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode),
      if ∀ B : layout.partition.parts,
          (F B).1.externalLabel =
            Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E)))
              (layout.evenBlocks B) then
        let d : ExternalInsertionWickDiagram Mode E n :=
          layout.assembleDiagram (Finset.univ : Finset (Fin n)) (fun B => (F B).1)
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
                Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E)))
                  (layout.evenBlocks B) then
              d.1.dysonAmplitude ε β g
                (Finset.restrictEvenOrder times
                  (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
            else 0 := by
  classical
  let condition : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) → Prop :=
    fun B d => d.externalLabel =
      Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E)))
        (layout.evenBlocks B)
  let weight : ∀ B : layout.partition.parts,
      ExternalInsertionDiagram (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
        ((B : Finset (Fin (2 * E))).card / 2) n
        (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) → ℂ :=
    fun B d =>
      ExternalInsertionWickDiagram.dysonAmplitude
        (d.slotCongr (Combinatorics.standardSlotEquiv
          (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
        ε β g (Finset.restrictEvenOrder times
          (B : Finset (Fin (2 * E))) (layout.evenBlocks B))
  calc
    _ = externalPartitionSourceSign layout.partition *
        ∑ F : layout.ConnectedBlockFamily
          (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
          if ∀ B, condition B (F B).1 then
            ∏ B, weight B (F B).1
          else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      simpa only [condition, weight, mul_ite, mul_zero] using
        (if_congr Iff.rfl
          (ExternalInsertionBlockLayout.assembleConnectedBlocks_signedDysonShuffleOrbit_eq_subsetTimes
            layout (fun B => (F B).1) (fun B => (F B).2) ε β g times) rfl)
    _ = externalPartitionSourceSign layout.partition *
        ∏ B : layout.partition.parts,
          ∑ d : {d : ExternalInsertionDiagram
              (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
              ((B : Finset (Fin (2 * E))).card / 2) n
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) //
                d.vertexGraph.Preconnected},
            if condition B d.1 then weight B d.1 else 0 := by
      apply congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
      calc
        _ = ∑ F : layout.ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
            ∏ B, if condition B (F B).1 then weight B (F B).1 else 0 := by
          apply Finset.sum_congr rfl
          intro F _
          by_cases h : ∀ B, condition B (F B).1
          · simp [h]
          · obtain ⟨B, hB⟩ := not_forall.mp h
            simp only [h, ↓reduceIte]
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ B) (by simp [hB])
        _ = _ :=
          (Fintype.prod_sum (fun (B : layout.partition.parts)
            (d : {d : ExternalInsertionDiagram
              (Common.FieldLabel Mode) (QuarticVertexLabel Mode)
              ((B : Finset (Fin (2 * E))).card / 2) n
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B) //
                d.vertexGraph.Preconnected}) =>
            if condition B d.1 then weight B d.1 else 0)).symm
    _ = _ := by
      apply congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
      apply Finset.prod_congr rfl
      intro B _
      let φ := ExternalInsertionDiagram.preconnectedSlotCongrEquiv
        (E := (B : Finset (Fin (2 * E))).card / 2)
        (ExternalLabel := Common.FieldLabel Mode)
        (InternalLabel := QuarticVertexLabel Mode)
        (Combinatorics.standardSlotEquiv (layout.interactionBlock (Finset.univ : Finset (Fin n)) B))
      exact Fintype.sum_equiv φ _ _ (fun _ => rfl)



open Classical in
/-- The physical Dyson coefficient in one fixed external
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
    (labels : Fin (2 * E) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (times : Fin (2 * E) → ℝ) :
    (∑ d : {d : {d : {d : ExternalInsertionWickDiagram Mode E n //
          HasNoVacuumComponent d.vertexGraph} //
          externalComponentPartition d.1.vertexGraph = π} //
        ((ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
          (E := E) (N := n) (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode) anchor π heven) d).1.1 = size},
       if d.1.1.1.externalLabel = labels then
         d.1.1.1.dysonAmplitude ε β g times else 0) =
      externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ d : {d : ExternalInsertionWickDiagram Mode
              ((B : Finset (Fin (2 * E))).card / 2) (size B) //
              d.vertexGraph.Preconnected},
            if d.1.externalLabel =
                Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B)
            then d.1.dysonAmplitude ε β g
              (Finset.restrictEvenOrder times
                (B : Finset (Fin (2 * E))) (heven B))
            else 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ
  let layout : ExternalInsertionBlockLayout E n :=
    ExternalInsertionBlockLayout.ofFamilyShuffle π heven σ
  let assembled : layout.ConnectedBlockFamily
      (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode) →
        ExternalInsertionWickDiagram Mode E n :=
    fun F => layout.assembleDiagram S (fun B => (F B).1)
  let order : Combinatorics.FamilySlotShuffleTo size n → (Fin S.card ≃ ↥S) :=
    fun τ => (S.orderIsoOfFin rfl).toEquiv.trans
      (fullInteractionSlotEquiv (σ.ambientRelabel τ)).symm
  have hlabels (F : layout.ConnectedBlockFamily
      (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode)) :
      (assembled F).externalLabel = labels ↔
        ∀ B : π.parts, (F B).1.externalLabel =
          Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B) :=
    layout.assembleDiagram_externalLabel_eq_iff S (fun B => (F B).1) labels
  have hOrbit (F : layout.ConnectedBlockFamily
      (ExternalLabel := Common.FieldLabel Mode)
      (InternalLabel := QuarticVertexLabel Mode)) :
      (∑ τ : Combinatorics.FamilySlotShuffleTo size n,
        (assembled F).orderedDysonAmplitude ε β g times (order τ)) =
      ∑ shuffle : (assembled F).ComponentInteractionOrderShuffle,
        (assembled F).orderedDysonAmplitude ε β g times
          ((assembled F).assembleInteractionOrder
            (assembled F).canonicalComponentInteractionOrders shuffle) := by
    let d : ExternalInsertionWickDiagram Mode E n := assembled F
    let hVac : HasNoVacuumComponent d.vertexGraph :=
      layout.hasNoVacuumComponent_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)
    have hpart : externalComponentPartition d.vertexGraph = π :=
      layout.externalComponentPartition_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)
    let reindex : d.vertexGraph.componentPartition.parts ≃ π.parts :=
      (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac).trans
        (Equiv.subtypeEquivRight (fun _ => by rw [hpart]))
    have hblock (C : d.vertexGraph.componentPartition.parts) :
        (reindex C : Finset (Fin (2 * E))) = C.1.toLeft :=
      vacuumFreeComponentsEquivExternalBlocks_apply d.vertexGraph hVac C
    let f : d.vertexGraph.componentPartition.parts → ℕ :=
      fun C => (interactionSector C.1).card
    have hsector (B : π.parts) :
        interactionSector (reindex.symm B).1 = layout.interactionBlock S B := by
      obtain ⟨e, -, he⟩ := π.part_surjOn B.2
      have hsource : (layout.sourceEquiv e).1 = B :=
        Subtype.ext ((layout.sourceEquiv_fst e).trans he)
      have hC : reindex.symm B =
          ⟨d.vertexGraph.componentBlock (Sum.inl e),
            d.vertexGraph.componentBlock_mem_componentPartition (Sum.inl e)⟩ := by
        apply reindex.injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply, hblock]
        exact (congrArg Subtype.val hsource.symm).trans
          (layout.assembleDiagram_componentExternalSector_external S (fun B => (F B).1) (fun B => (F B).2) e).symm
      rw [hC]
      exact (layout.assembleDiagram_componentInteractionSector_external S (fun B => (F B).1) (fun B => (F B).2) e).trans
        (congrArg (layout.interactionBlock S) hsource)
    have hs : (fun B => f (reindex.symm B)) = size := by
      funext B
      exact (congrArg Finset.card (hsector B)).trans
        (ExternalInsertionBlockLayout.ofFamilyShuffle_interactionBlock_card π heven σ B)
    have ht : S.card = n := by simp [S]
    let rename := Combinatorics.FamilySlotShuffleTo.reindexEquiv (total := S.card)
      reindex.symm f
    let castSize : Combinatorics.FamilySlotShuffleTo (fun B => f (reindex.symm B)) S.card ≃
        Combinatorics.FamilySlotShuffleTo size S.card :=
      Equiv.cast (congrArg (fun s => Combinatorics.FamilySlotShuffleTo s S.card) hs)
    let castTotal := Combinatorics.FamilySlotShuffleTo.castTotalEquiv ht (size := size)
    let ψ : d.ComponentInteractionOrderShuffle ≃ Combinatorics.FamilySlotShuffleTo size n :=
      rename.trans (castSize.trans castTotal)
    let canonical := d.canonicalComponentInteractionShuffle
    have hcanon (v : Fin S.card) :
        ((S.orderIsoOfFin rfl).toEquiv v).1 = Fin.cast ht v :=
      Combinatorics.univ_orderIsoOfFin_apply ht v
    have hreference : ψ canonical = σ := by
      apply Combinatorics.FamilySlotShuffleTo.eq_of_same_owner
      intro v
      change ((castTotal (castSize (rename canonical))).slotEquiv.symm v).1 = _
      rw [Combinatorics.FamilySlotShuffleTo.castTotalEquiv_owner,
        Combinatorics.FamilySlotShuffleTo.castSize_owner hs,
        Combinatorics.FamilySlotShuffleTo.reindexEquiv_owner]
      change reindex (canonical.slotEquiv.symm (Fin.cast ht.symm v)).1 = _
      rw [d.canonicalComponentInteractionShuffle_owner]
      let w := (S.orderIsoOfFin rfl).toEquiv (Fin.cast ht.symm v)
      have hw : w.1 = v := (hcanon _).trans (by simp)
      have hC : (interactionSectorComponentEquiv d.vertexGraph w).1 =
          ⟨d.vertexGraph.componentBlock (Sum.inr w),
            d.vertexGraph.componentBlock_mem_componentPartition (Sum.inr w)⟩ :=
        Subtype.ext (interactionSectorComponentEquiv_fst d.vertexGraph w)
      change reindex (interactionSectorComponentEquiv d.vertexGraph w).1 = _
      rw [hC]
      apply Subtype.ext
      change (vacuumFreeComponentsEquivExternalBlocks d.vertexGraph hVac
        ⟨d.vertexGraph.componentBlock (Sum.inr w),
          d.vertexGraph.componentBlock_mem_componentPartition (Sum.inr w)⟩).1 = _
      rw [← d.externalBlockLayout_interactionOwner hVac anchor w]
      exact (layout.externalBlockLayout_assembleDiagram_interactionOwner S (fun B => (F B).1) (fun B => (F B).2) anchor w).trans
        (congrArg (fun a => (layout.interactionOwner a : Finset (Fin (2 * E)))) hw)
    have hperm (ρ : d.ComponentInteractionOrderShuffle) :
        (ψ canonical).ambientRelabel (ψ ρ) =
          ((Fin.castOrderIso ht).symm.toEquiv.trans
            (canonical.ambientRelabel ρ)).trans (Fin.castOrderIso ht).toEquiv := by
      change (castTotal (castSize (rename canonical))).ambientRelabel
        (castTotal (castSize (rename ρ))) = _
      rw [Combinatorics.FamilySlotShuffleTo.castTotalEquiv_ambientRelabel,
        Combinatorics.FamilySlotShuffleTo.castSize_ambientRelabel hs,
        Combinatorics.FamilySlotShuffleTo.reindexEquiv_ambientRelabel]
    symm
    refine Fintype.sum_equiv ψ _ _ (fun ρ => ?_)
    change d.orderedDysonAmplitude ε β g times
      (d.assembleInteractionOrder d.canonicalComponentInteractionOrders ρ) =
      d.orderedDysonAmplitude ε β g times (order (ψ ρ))
    apply congrArg (d.orderedDysonAmplitude ε β g times)
    rw [d.assembleInteractionOrder_eq_canonicalRelabel]
    apply Equiv.ext
    intro v
    apply Subtype.ext
    change ((S.orderIsoOfFin rfl).toEquiv ((canonical.ambientRelabel ρ).symm v)).1 =
      (σ.ambientRelabel (ψ ρ)).symm (((S.orderIsoOfFin rfl).toEquiv v).1)
    rw [hcanon, hcanon, ← hreference, hperm]
    apply Fin.ext
    rfl
  have hPhysical :=
    ExternalInsertionBlockLayout.sum_physicalFixedSizeDyson_eq_referenceOrdered
      anchor π heven σ labels ε β hβ g times
  calc
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ F : layout.ConnectedBlockFamily
              (ExternalLabel := Common.FieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode),
            if (assembled F).externalLabel = labels then
              (assembled F).orderedDysonAmplitude ε β g times (order τ)
            else 0 := by
          simpa only [assembled, order, S, layout] using hPhysical
    _ = ∑ F : layout.ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if (assembled F).externalLabel = labels then
            ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
              (assembled F).orderedDysonAmplitude ε β g times (order τ)
          else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro F _
          rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = ∑ F : layout.ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if ∀ B : π.parts,
              (F B).1.externalLabel =
                Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B) then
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
                  Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B)
              then d.1.dysonAmplitude ε β g
                (Finset.restrictEvenOrder times
                  (B : Finset (Fin (2 * E))) (heven B))
              else 0 := by
          exact ExternalInsertionBlockLayout.sum_signedDysonShuffleOrbits_eq_prod_standardized
            layout ε β g labels times
    _ = _ := by
          apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
          exact Finset.prod_congr rfl (fun B _ => by
            rw [ExternalInsertionBlockLayout.ofFamilyShuffle_interactionBlock_card
              π heven σ B])

end Fermionic
end SecondQuantization
