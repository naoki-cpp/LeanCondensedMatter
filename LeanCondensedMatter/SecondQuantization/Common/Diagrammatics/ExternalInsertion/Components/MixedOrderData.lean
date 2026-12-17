import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.TimeOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder

set_option linter.style.header false

/-!
# Component-local mixed-order external-insertion data

A restricted external-insertion component retains its interaction vertices as a subset of the
ambient slots. Increasing reindexing assigns consecutive `Fin m` slots and pulls back the times.
The mixed-position shuffle combines inverse local time orders, the fixed component leg shuffle,
and the ambient time order. Its order and partner preservation identify the component-local
normalized pairs with all ambient normalized pairs. Timed-field and thermal-kernel locality
belong to Fermionic consumers.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*}

/-- Reindex one connected component by consecutive interaction slots while preserving the canonical
component external order and restricted pairing. -/
noncomputable def ExternalInsertionDiagram.componentOrderedDiagram {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (B : d.vertexGraph.componentPartition.parts) :
    ExternalInsertionDiagram ExternalLabel InternalLabel (d.externalPairCount B)
      (interactionSector B.1).card Finset.univ :=
  (d.restrictComponent B).slotCongr
    (Combinatorics.standardSlotEquiv (interactionSector B.1))

/-- Vertex weights factor over the standardized connected components in any commutative monoid. -/
theorem ExternalInsertionDiagram.vertexWeight_eq_prod_componentOrderedDiagram
    {E n : ℕ} {M : Type*} [CommMonoid M]
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (w : InternalLabel → M) :
    d.vertexWeight w = ∏ B : d.vertexGraph.componentPartition.parts,
      (d.componentOrderedDiagram B).vertexWeight w := by
  classical
  calc
    _ = ∏ B : d.vertexGraph.componentPartition.parts, (d.restrictComponent B).vertexWeight w := by
      simpa only [ExternalInsertionDiagram.vertexWeight, ExternalInsertionDiagram.restrictComponent,
        ExternalInsertionDiagram.ofData_vertexLabel] using
        (prod_eq_prod_interactionSectors d.vertexGraph (fun v => w (d.vertexLabel v)))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro B _
      rw [ExternalInsertionDiagram.componentOrderedDiagram, ExternalInsertionDiagram.slotCongr_vertexWeight]

/-- External times of one component in its canonical increasing external-slot order. -/
noncomputable def ExternalInsertionDiagram.componentExternalTime {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) → ℝ :=
  fun e => externalTime ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1

/-- Interaction times of one component in canonical increasing local interaction-slot order. -/
noncomputable def ExternalInsertionDiagram.componentInteractionTime {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (interactionSector B.1).card → ℝ :=
  fun v => σ ((interactionSector B.1).orderIsoOfFin rfl v).1

section Position

variable {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)

private noncomputable def componentMixedSlotEquiv :
    (Σ B : d.vertexGraph.componentPartition.parts,
      Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) ≃
      Fin (2 * (2 * n + E)) :=
  (Equiv.sigmaCongrRight fun B =>
    (externalInsertionStandardToMixedAtomicPositionEquiv
      (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm).trans
    (d.componentLegShuffle.slotEquiv.trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm)

/-- In mixed-time coordinates, a component leg denotes its original ambient
source or interaction vertex and the same local quartic index. -/
private theorem componentMixedSlotEquiv_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    componentMixedSlotEquiv d externalTime σ ⟨B, p⟩ =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((interactionSector B.1).orderIsoOfFin rfl v).1) id)
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) := by
  let T := interactionSector B.1
  have hfixed (leg : Fin (2 * d.externalPairCount B) ⊕ (Fin T.card × Fin 4)) :
      (FiniteIndex.singletonBlockUnivEquiv (r := 2) E n).symm
          (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
            (Prod.map (fun v => (T.orderIsoOfFin rfl v).1) id) leg) =
        d.componentDiagramLeg B
          ((FiniteIndex.singletonBlockCongr (r := 2) (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T)).symm
            ((FiniteIndex.singletonBlockUnivEquiv (r := 2) (d.externalPairCount B) T.card).symm leg)) := by
    cases leg with
    | inl e =>
        change _ = d.componentDiagramLeg B
          (FiniteIndex.singletonBlockCongr (r := 2) (Combinatorics.standardSlotEquiv T).symm
            (FiniteIndex.singletonIndex (r := 2) (d.externalPairCount B) _ e))
        rw [FiniteIndex.singletonBlockCongr_singletonIndex, d.componentDiagramLeg_external B]
        rfl
    | inr vl =>
        rcases vl with ⟨v, l⟩
        change _ = d.componentDiagramLeg B
          (FiniteIndex.singletonBlockCongr (r := 2) (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T).symm
            (FiniteIndex.blockIndex ⟨v, Finset.mem_univ _⟩ l))
        rw [FiniteIndex.singletonBlockCongr_blockIndex, d.componentDiagramLeg_interaction B]
        rfl
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  unfold componentMixedSlotEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  rw [Equiv.apply_symm_apply, d.componentLegShuffle_slotEquiv_apply,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition,
    hfixed, ← externalInsertionFullSlotLegEquiv_mixedTimeAmbientPositionEquiv,
    Equiv.symm_apply_apply, FiniteIndex.singletonBlockCongr_standardize]
  rfl

/-- The fixed component shuffle reindexed by the local and ambient mixed-time
orders. Increasing source and interaction enumerations preserve each
component's order, including the original-slot tie break. -/
noncomputable def ExternalInsertionDiagram.componentMixedPositionShuffle :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
      (2 * (2 * n + E)) where
  slotEquiv := componentMixedSlotEquiv d externalTime σ
  strictMono := fun B a b hab => by
    change componentMixedSlotEquiv d externalTime σ ⟨B, a⟩ <
      componentMixedSlotEquiv d externalTime σ ⟨B, b⟩
    rw [componentMixedSlotEquiv_apply, componentMixedSlotEquiv_apply]
    exact externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (fun _ _ h => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono h)
      (fun _ _ h => ((interactionSector B.1).orderIsoOfFin rfl).strictMono h)
      externalTime σ hab

/-- The mixed shuffle sends each component-local atomic leg to its ambient
position without changing its represented source or interaction leg. -/
theorem ExternalInsertionDiagram.componentMixedPositionShuffle_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩ =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((interactionSector B.1).orderIsoOfFin rfl v).1) id)
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) :=
  componentMixedSlotEquiv_apply d externalTime σ B p

/-- Transporting the mixed-time pairing through the component shuffle
preserves each partner. -/
theorem ExternalInsertionDiagram.pairingInMixedOrder_partner_componentMixedPositionShuffle
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (d.pairingInMixedOrder externalTime σ).partner
        ((d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩) =
      (d.componentMixedPositionShuffle externalTime σ).slotEquiv
        ⟨B, ((d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).partner p⟩ := by
  have hlocal :
      (d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) =
        (d.restrictComponent B).pairing.transport
          (externalInsertionStandardToMixedAtomicPositionEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm :=
    ExternalInsertionDiagram.supportSlotCongr_pairingInMixedOrder _
      (d.restrictComponent B) (d.componentExternalTime externalTime B) σ
  rw [hlocal]
  simp only [ExternalInsertionDiagram.componentMixedPositionShuffle, componentMixedSlotEquiv,
    Equiv.trans_apply, Equiv.sigmaCongrRight_apply, ExternalInsertionDiagram.pairingInMixedOrder,
    PairingOn.transport_partner, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    d.componentLegShuffle_slotEquiv_apply, d.componentDiagramLeg_restrictComponent_pairing_partner]

/-- Identify local normalized Wick pairs with the ambient normalized pairs.
The mixed shuffle preserves the order of both endpoints within each component. -/
noncomputable def ExternalInsertionDiagram.componentMixedPairEquiv :
    (Σ B : d.vertexGraph.componentPartition.parts,
      ((d.componentOrderedDiagram B).pairingInMixedOrder
        (d.componentExternalTime externalTime B)
        (d.componentInteractionTime σ B)).NormalizedPair) ≃
      (d.pairingInMixedOrder externalTime σ).NormalizedPair :=
  (d.pairingInMixedOrder externalTime σ).normalizedPairSigmaEquiv
    (fun B => (d.componentOrderedDiagram B).pairingInMixedOrder
      (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B))
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv
    (d.pairingInMixedOrder_partner_componentMixedPositionShuffle externalTime σ)
    (d.componentMixedPositionShuffle externalTime σ).strictMono

/-- The mixed component-pair equivalence applies the mixed shuffle to both endpoints. -/
@[simp]
theorem ExternalInsertionDiagram.componentMixedPairEquiv_apply
    (B : d.vertexGraph.componentPartition.parts)
    (pr : ((d.componentOrderedDiagram B).pairingInMixedOrder
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)).NormalizedPair) :
    (d.componentMixedPairEquiv externalTime σ ⟨B, pr⟩).1 =
      ((d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, pr.1.1⟩,
        (d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, pr.1.2⟩) :=
  PairingOn.normalizedPairSigmaEquiv_apply _ _ _
    (d.pairingInMixedOrder_partner_componentMixedPositionShuffle externalTime σ)
    (d.componentMixedPositionShuffle externalTime σ).strictMono B pr

end Position

end Common
end SecondQuantization
