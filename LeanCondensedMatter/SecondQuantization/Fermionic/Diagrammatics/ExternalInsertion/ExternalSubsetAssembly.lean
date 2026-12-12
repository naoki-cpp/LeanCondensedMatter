import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.InteractionPictureVertexDyson
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ComponentIntegral
import Mathlib.Data.Fintype.EquivFin
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction

set_option linter.style.header false

/-!
# Full-order external-subset component sums

Identify the canonical increasing order of external field subsets with the
source labels and times of connected components. Factor the full order sum
and cancel the owner multiplicity against local interaction factorials.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {E : ℕ}

-- Transport the indexed arguments before evaluating the amplitude.
private theorem sum_orderedDysonAmplitude_eq_of_heq {p q m k : ℕ}
    (d₁ : ExternalInsertionWickDiagram Mode p m)
    (d₂ : ExternalInsertionWickDiagram Mode q k)
    (t₁ : Fin (2 * p) → ℝ) (t₂ : Fin (2 * q) → ℝ)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (hp : p = q) (hm : m = k) (hd : HEq d₁ d₂) (ht : HEq t₁ t₂) :
    (∑ order, d₁.orderedDysonAmplitude ε β g t₁ order) =
      ∑ order, d₂.orderedDysonAmplitude ε β g t₂ order := by
  subst q
  subst k
  rw [eq_of_heq hd, eq_of_heq ht]

/-- The full interaction-order sum is preserved by component restriction and standardization. -/
theorem ExternalInsertionBlockLayout.assembleConnectedBlocks_componentOrderedSum_eq_local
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
    (∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        (d.componentOrderedDiagram C) ε β g
        (d.componentExternalTime externalTime C) order) =
      ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        ((F (layout.sourceEquiv e).1).slotCongr
          (Combinatorics.standardSlotEquiv
            (layout.interactionBlock (Finset.univ : Finset (Fin n))
              (layout.sourceEquiv e).1))) ε β g
        (fun i => externalTime
          (layout.sourceEquiv.symm ⟨(layout.sourceEquiv e).1, i⟩)) order := by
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
  exact sum_orderedDysonAmplitude_eq_of_heq
    (d.componentOrderedDiagram C)
    ((F B).slotCongr (Combinatorics.standardSlotEquiv
      (layout.interactionBlock S B)))
    (d.componentExternalTime externalTime C)
    (fun i => externalTime (layout.sourceEquiv.symm ⟨B, i⟩))
    ε β g hcount (congrArg Finset.card hsector) hordered htimes

/-- The full global order sum factors into local full-order sums and the external Koszul sign. -/
theorem ExternalInsertionBlockLayout.assembleConnectedBlocks_orderedSum_eq_subsetTimes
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
    (∑ order, d.orderedDysonAmplitude ε β g externalTime order) =
      externalPartitionSourceSign layout.partition *
        ∏ B : layout.partition.parts,
          ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
            ((F B).slotCongr (Combinatorics.standardSlotEquiv
              (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
            ε β g (Finset.restrictEvenOrder externalTime
              (B : Finset (Fin (2 * E))) (layout.evenBlocks B)) order := by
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
      (∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
          (d.componentOrderedDiagram (reindex.symm B)) ε β g
          (d.componentExternalTime externalTime (reindex.symm B)) order) =
        ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
          ((F B).slotCongr (Combinatorics.standardSlotEquiv
            (layout.interactionBlock S B)))
          ε β g (fun i => externalTime (layout.sourceEquiv.symm ⟨B, i⟩)) order := by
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
    have h := ExternalInsertionBlockLayout.assembleConnectedBlocks_componentOrderedSum_eq_local
      layout F hconnected ε β g externalTime e
    rw [hsource] at h
    simpa only [d, S] using h
  let blockOrder := Fintype.equivFin d.vertexGraph.componentPartition.parts
  change (∑ order, d.orderedDysonAmplitude ε β g externalTime order) = _
  rw [d.sum_orderedDysonAmplitude_eq_mul_prod_componentIntegrals
    ε β g externalTime blockOrder,
    ← externalPartitionSourceSign_eq_componentExternalOrderSign_of_vacuumFree d hVac blockOrder,
    hpart]
  apply congrArg (fun z : ℂ => externalPartitionSourceSign layout.partition * z)
  exact (Equiv.prod_comp reindex.symm
    (fun C : d.vertexGraph.componentPartition.parts =>
      ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        (d.componentOrderedDiagram C) ε β g
        (d.componentExternalTime externalTime C) order)).symm.trans
    (Finset.prod_congr rfl (fun B _ => hlocal B))

open Classical in
/-- Sum the full-order factorization over independent connected families and standardize the local supports. -/
theorem ExternalInsertionBlockLayout.sum_orderedSums_eq_prod_standardized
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
        ∑ order, d.orderedDysonAmplitude ε β g times order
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
              ∑ order, d.1.orderedDysonAmplitude ε β g
                (Finset.restrictEvenOrder times
                  (B : Finset (Fin (2 * E))) (layout.evenBlocks B)) order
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
      ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
        (d.slotCongr (Combinatorics.standardSlotEquiv
          (layout.interactionBlock (Finset.univ : Finset (Fin n)) B)))
        ε β g (Finset.restrictEvenOrder times
          (B : Finset (Fin (2 * E))) (layout.evenBlocks B)) order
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
          (ExternalInsertionBlockLayout.assembleConnectedBlocks_orderedSum_eq_subsetTimes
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
/-- Averaging over all orders of a labelled preconnected family multiplies
the physical canonical-order diagram sum by the factorial. -/
private theorem sum_preconnected_orderedDyson_eq_factorial_mul
    {K m : ℕ} (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : {d : ExternalInsertionWickDiagram Mode K m // d.vertexGraph.Preconnected},
      if d.1.externalLabel = labels then
        ∑ order, d.1.orderedDysonAmplitude ε β g times order
      else 0) =
      (m.factorial : ℂ) *
        ∑ d : {d : ExternalInsertionWickDiagram Mode K m // d.vertexGraph.Preconnected},
          if d.1.externalLabel = labels then d.1.dysonAmplitude ε β g times else 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ
  let canonical : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let P := {d : ExternalInsertionWickDiagram Mode K m // d.vertexGraph.Preconnected}
  let A (d : P) (order : Fin S.card ≃ ↥S) : ℂ :=
    if d.1.externalLabel = labels then d.1.orderedDysonAmplitude ε β g times order else 0
  let C (d : P) : ℂ :=
    if d.1.externalLabel = labels then d.1.dysonAmplitude ε β g times else 0
  have horder (order : Fin S.card ≃ ↥S) :
      (∑ d : P, C d) = ∑ d : P, A d order := by
    let e := canonical.symm.trans order
    let φ : P ≃ P := ExternalInsertionDiagram.preconnectedSlotCongrEquiv e
    have he : canonical.trans e = order := by ext i; simp [e]
    refine Fintype.sum_equiv φ C (fun d => A d order) ?_
    intro d
    change (if d.1.externalLabel = labels then d.1.dysonAmplitude ε β g times else 0) =
      (if (d.1.slotCongr e).externalLabel = labels then
        ExternalInsertionWickDiagram.orderedDysonAmplitude (d.1.slotCongr e)
          ε β g times order else 0)
    rw [ExternalInsertionDiagram.slotCongr_externalLabel]
    have hamplitude := d.1.dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
      e ε β hβ g times
    change _ = ExternalInsertionWickDiagram.orderedDysonAmplitude (d.1.slotCongr e)
      ε β g times (canonical.trans e) at hamplitude
    rw [he] at hamplitude
    exact if_congr Iff.rfl hamplitude rfl
  have hcard : Fintype.card (Fin S.card ≃ ↥S) = m.factorial := by
    rw [Fintype.card_equiv canonical, Fintype.card_fin]
    simp [S]
  calc
    _ = ∑ d : P, ∑ order : Fin S.card ≃ ↥S, A d order := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hl : d.1.externalLabel = labels
      · simp only [A, hl, ite_true]
        apply Finset.sum_congr
        · ext order
          exact ⟨fun _ => Finset.mem_univ order, fun _ => Finset.mem_univ order⟩
        · intro order _; rfl
      · simp [A, hl]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← horder]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

open Classical in
/-- Full-order sums over the actual fixed-size fiber. The count of owner
assignments cancels the product of local factorials. -/
theorem ExternalInsertionBlockLayout.sum_physicalFixedSizeOrderedDyson_eq_factorial_mul_signedProduct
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
         ∑ order, d.1.1.1.orderedDysonAmplitude ε β g times order
       else 0) =
      (n.factorial : ℂ) * (externalPartitionSourceSign π *
        ∏ B : π.parts,
          ∑ d : {d : ExternalInsertionWickDiagram Mode
              ((B : Finset (Fin (2 * E))).card / 2) (size B) //
              d.vertexGraph.Preconnected},
            if d.1.externalLabel =
                Finset.restrictEvenOrder labels (B : Finset (Fin (2 * E))) (heven B)
            then d.1.dysonAmplitude ε β g
              (Finset.restrictEvenOrder times
                (B : Finset (Fin (2 * E))) (heven B))
            else 0) := by
  classical
  let e := ExternalInsertionBlockLayout.fixedPartitionPhysicalFixedSizeEquiv
    (E := E) (N := n) (ExternalLabel := Common.FieldLabel Mode)
    (InternalLabel := QuarticVertexLabel Mode) anchor π heven size
  let L (τ : Combinatorics.FamilySlotShuffleTo size n) :=
    ExternalInsertionBlockLayout.ofFamilyShuffle π heven τ
  let S : Finset (Fin n) := Finset.univ
  let W (B : π.parts) : ℂ :=
    ∑ d : {d : ExternalInsertionWickDiagram Mode
        ((B : Finset (Fin (2 * E))).card / 2) (size B) //
        d.vertexGraph.Preconnected},
      if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B)
      then d.1.dysonAmplitude ε β g (Finset.restrictEvenOrder times B.1 (heven B))
      else 0
  have hlocal (τ : Combinatorics.FamilySlotShuffleTo size n) :
      (∑ F : (L τ).ConnectedBlockFamily
          (ExternalLabel := Common.FieldLabel Mode)
          (InternalLabel := QuarticVertexLabel Mode),
        if ((L τ).assembleDiagram S (fun B => (F B).1)).externalLabel = labels then
          ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
              ((L τ).assembleDiagram S (fun B => (F B).1)) ε β g times order
        else 0) =
        externalPartitionSourceSign π *
          ∏ B : π.parts, ((size B).factorial : ℂ) * W B := by
    calc
      _ = ∑ F : (L τ).ConnectedBlockFamily
            (ExternalLabel := Common.FieldLabel Mode)
            (InternalLabel := QuarticVertexLabel Mode),
          if ∀ B : π.parts, (F B).1.externalLabel =
            Finset.restrictEvenOrder labels B.1 (heven B) then
            ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
                ((L τ).assembleDiagram S (fun B => (F B).1)) ε β g times order
          else 0 := by
        apply Finset.sum_congr rfl
        intro F _
        exact if_congr ((L τ).assembleDiagram_externalLabel_eq_iff S (fun B => (F B).1) labels) rfl rfl
      _ = externalPartitionSourceSign π *
            ∏ B : π.parts,
              ∑ d : {d : ExternalInsertionWickDiagram Mode
                  (B.1.card / 2) ((L τ).interactionBlock S B).card //
                  d.vertexGraph.Preconnected},
                if d.1.externalLabel = Finset.restrictEvenOrder labels B.1 (heven B) then
                  ∑ order, d.1.orderedDysonAmplitude ε β g
                    (Finset.restrictEvenOrder times B.1 (heven B)) order
                else 0 :=
        ExternalInsertionBlockLayout.sum_orderedSums_eq_prod_standardized (L τ) ε β g labels times
      _ = _ := by
        apply congrArg (fun z : ℂ => externalPartitionSourceSign π * z)
        apply Finset.prod_congr rfl
        intro B _
        rw [show ((L τ).interactionBlock S B).card = size B from
          ExternalInsertionBlockLayout.ofFamilyShuffle_interactionBlock_card π heven τ B]
        exact sum_preconnected_orderedDyson_eq_factorial_mul ε β hβ g
          (Finset.restrictEvenOrder labels B.1 (heven B))
          (Finset.restrictEvenOrder times B.1 (heven B))
  have hcard : Fintype.card (Combinatorics.FamilySlotShuffleTo size n) *
      ∏ B : π.parts, (size B).factorial = n.factorial := by
    have h := Fintype.card_congr
      (Combinatorics.familyOrderDecompositionEquivOfSize (total := n)
        (fun B : π.parts => Fin (size B)) size (fun _ => Fintype.card_fin _)
        σ.slotEquiv.symm)
    simp only [Combinatorics.FamilyOrdersOf, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_perm, Fintype.card_fin] at h
    exact (mul_comm _ _).trans h.symm
  calc
    _ = ∑ τ : Combinatorics.FamilySlotShuffleTo size n,
          ∑ F : (L τ).ConnectedBlockFamily
              (ExternalLabel := Common.FieldLabel Mode)
              (InternalLabel := QuarticVertexLabel Mode),
            if ((L τ).assembleDiagram S (fun B => (F B).1)).externalLabel = labels then
              ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
                  ((L τ).assembleDiagram S (fun B => (F B).1)) ε β g times order
            else 0 := by
          let weight (z : Σ τ : Combinatorics.FamilySlotShuffleTo size n,
              (L τ).ConnectedBlockFamily (ExternalLabel := Common.FieldLabel Mode)
                (InternalLabel := QuarticVertexLabel Mode)) : ℂ :=
            if ((L z.1).assembleDiagram S (fun B => (z.2 B).1)).externalLabel = labels then
              ∑ order, ExternalInsertionWickDiagram.orderedDysonAmplitude
                ((L z.1).assembleDiagram S (fun B => (z.2 B).1)) ε β g times order
            else 0
          calc
            _ = ∑ z, weight z := by
              refine Fintype.sum_equiv e _ weight (fun d => ?_)
              have hd := congrArg (fun z => z.1.1.1) (e.symm_apply_apply d)
              change (L (e d).1).assembleDiagram S (fun B => ((e d).2 B).1) = d.1.1.1 at hd
              dsimp only [weight]
              rw [hd]
            _ = _ := Fintype.sum_sigma weight
    _ = _ := by
      simp_rw [hlocal]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib]
      have hc : (Fintype.card (Combinatorics.FamilySlotShuffleTo size n) : ℂ) *
          ∏ B : π.parts, ((size B).factorial : ℂ) = (n.factorial : ℂ) := by
        exact_mod_cast hcard
      change _ = (n.factorial : ℂ) * (externalPartitionSourceSign π * ∏ B, W B)
      rw [← hc]
      ring

end Fermionic
end SecondQuantization
