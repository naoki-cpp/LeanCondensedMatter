import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.LegOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents.Restriction
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.MixedTimePairing
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign
import LeanCondensedMatter.Math.Combinatorics.Permutation.SigmaPermutationSign

set_option linter.style.header false

/-!
# Mixed-time order on graph components

Increasing source and interaction embeddings preserve each local time order,
including the fixed tie break. The component shuffle preserves partner
positions and normalized endpoints. Its relative permutation accounts for
the difference between fixed and mixed orders without choosing statistics.
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

open SecondQuantization.Common

open Combinatorics
open scoped BigOperators

variable {ExternalLabel InternalLabel : Type*} {r : ℕ}

/-- Reindex one connected component by consecutive interaction slots while preserving the canonical
component external order and restricted pairing. -/
noncomputable def componentOrderedDiagram {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (B : d.vertexGraph.componentPartition.parts) :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (d.externalPairCount B)
      (interactionSector B.1).card Finset.univ :=
  (d.restrictComponent B).slotCongr
    (Combinatorics.standardSlotEquiv (interactionSector B.1))

/-- Vertex weights factor over the standardized connected components in any commutative monoid. -/
theorem vertexWeight_eq_prod_componentOrderedDiagram
    {E n : ℕ} {M : Type*} [CommMonoid M]
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (w : InternalLabel → M) :
    d.vertexWeight w = ∏ B : d.vertexGraph.componentPartition.parts,
      (d.componentOrderedDiagram B).vertexWeight w := by
  classical
  calc
    _ = ∏ B : d.vertexGraph.componentPartition.parts, (d.restrictComponent B).vertexWeight w := by
      simpa only [VertexDiagram.EvenBlocks.vertexWeight, VertexDiagram.EvenBlocks.restrictComponent,
        VertexDiagram.EvenBlocks.ofData_vertexLabel] using
        (prod_eq_prod_interactionSectors d.vertexGraph (fun v => w (d.vertexLabel v)))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro B _
      rw [VertexDiagram.EvenBlocks.componentOrderedDiagram, VertexDiagram.EvenBlocks.slotCongr_vertexWeight]

/-- External times of one component in its canonical increasing external-slot order. -/
noncomputable def componentExternalTime {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) → ℝ :=
  fun e => externalTime ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1

/-- Interaction times of one component in canonical increasing local interaction-slot order. -/
noncomputable def componentInteractionTime {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (interactionSector B.1).card → ℝ :=
  fun v => σ ((interactionSector B.1).orderIsoOfFin rfl v).1

section Position

variable {E n : ℕ}
    (d : VertexDiagram.EvenBlocks 2 ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)

private noncomputable def componentMixedSlotEquiv :
    (Σ B : d.vertexGraph.componentPartition.parts,
      Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) ≃
      Fin (2 * (2 * n + E)) :=
  (Equiv.sigmaCongrRight fun B =>
    (legOrderPerm
      (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm).trans
    (d.componentLegShuffle.slotEquiv.trans
      (ambientLegPositionEquiv externalTime σ).symm)

/-- In mixed-time coordinates, a component leg denotes its original ambient
source or interaction vertex and the same local quartic index. -/
private theorem componentMixedSlotEquiv_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    componentMixedSlotEquiv d externalTime σ ⟨B, p⟩ =
      timeOrderedLegPosition externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((interactionSector B.1).orderIsoOfFin rfl v).1) id)
          (timeOrderedLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) := by
  let T := interactionSector B.1
  have hfixed (leg : Fin (2 * d.externalPairCount B) ⊕ (Fin T.card × Fin 4)) :
      (FiniteIndex.singletonBlockUnivEquiv (r := 2) E n).symm
          (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
            (Prod.map (fun v => (T.orderIsoOfFin rfl v).1) id) leg) =
        d.componentLegShuffle.slotEquiv ⟨B,
          (FiniteIndex.singletonBlockCongr (r := 2) (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T)).symm
            ((FiniteIndex.singletonBlockUnivEquiv (r := 2) (d.externalPairCount B) T.card).symm leg)⟩ := by
    cases leg with
    | inl e =>
        change _ = d.componentLegShuffle.slotEquiv ⟨B,
          FiniteIndex.singletonBlockCongr (r := 2) (Combinatorics.standardSlotEquiv T).symm
            (FiniteIndex.singletonIndex (r := 2) (d.externalPairCount B) _ e)⟩
        rw [FiniteIndex.singletonBlockCongr_singletonIndex, d.componentLegShuffle_singletonIndex B]
        rfl
    | inr vl =>
        rcases vl with ⟨v, l⟩
        change _ = d.componentLegShuffle.slotEquiv ⟨B,
          FiniteIndex.singletonBlockCongr (r := 2) (E := d.externalPairCount B)
            (Combinatorics.standardSlotEquiv T).symm
            (FiniteIndex.blockIndex ⟨v, Finset.mem_univ _⟩ l)⟩
        rw [FiniteIndex.singletonBlockCongr_blockIndex, d.componentLegShuffle_blockIndex B]
        rfl
  apply (ambientLegPositionEquiv externalTime σ).injective
  unfold componentMixedSlotEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  rw [Equiv.apply_symm_apply, ambientLegPositionEquiv_legPosition,
    hfixed, ← singletonBlockUnivEquiv_ambientLegPositionEquiv,
    Equiv.symm_apply_apply, FiniteIndex.singletonBlockCongr_standardize]
  rfl

/-- The fixed component shuffle reindexed by the local and ambient mixed-time
orders. Increasing source and interaction enumerations preserve each
component's order, including the original-slot tie break. -/
noncomputable def componentMixedPositionShuffle :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (2 * (interactionSector B.1).card + d.externalPairCount B))
      (2 * (2 * n + E)) where
  slotEquiv := componentMixedSlotEquiv d externalTime σ
  strictMono := fun B a b hab => by
    change componentMixedSlotEquiv d externalTime σ ⟨B, a⟩ <
      componentMixedSlotEquiv d externalTime σ ⟨B, b⟩
    rw [componentMixedSlotEquiv_apply, componentMixedSlotEquiv_apply]
    exact timeOrderedLegPosition_map_strictMono
      (fun _ _ h => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono h)
      (fun _ _ h => ((interactionSector B.1).orderIsoOfFin rfl).strictMono h)
      externalTime σ hab

/-- The mixed shuffle sends each component-local atomic leg to its ambient
position without changing its represented source or interaction leg. -/
theorem componentMixedPositionShuffle_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (2 * (interactionSector B.1).card + d.externalPairCount B))) :
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩ =
      timeOrderedLegPosition externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((interactionSector B.1).orderIsoOfFin rfl v).1) id)
          (timeOrderedLegEquiv
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) :=
  componentMixedSlotEquiv_apply d externalTime σ B p

/-- Transporting the mixed-time pairing through the component shuffle
preserves each partner. -/
theorem pairingInMixedOrder_partner_componentMixedPositionShuffle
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
          (legOrderPerm
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm :=
    VertexDiagram.EvenBlocks.supportSlotCongr_pairingInMixedOrder _
      (d.restrictComponent B) (d.componentExternalTime externalTime B) σ
  rw [hlocal]
  simp only [VertexDiagram.EvenBlocks.componentMixedPositionShuffle, componentMixedSlotEquiv,
    Equiv.trans_apply, Equiv.sigmaCongrRight_apply, VertexDiagram.EvenBlocks.pairingInMixedOrder,
    PairingOn.transport_partner, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    d.componentLegShuffle_restrictComponent_partner]

/-- Identify local normalized Wick pairs with the ambient normalized pairs.
The mixed shuffle preserves the order of both endpoints within each component. -/
noncomputable def componentMixedPairEquiv :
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
theorem componentMixedPairEquiv_apply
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

/-- Relative permutation from fixed component-local atomic positions to mixed-time component-local
atomic positions. -/
noncomputable def relativeComponentShuffle
    {E n : ℕ}
    (d : VertexDiagram.EvenBlocks 2 ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm (Fin (2 * (2 * n + E))) :=
  (FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle).ambientRelabel
    (d.componentMixedPositionShuffle externalTime σ)

/-- The relative component shuffle sign is the ambient mixed-time ordering sign times the product
of the component-local mixed-time ordering signs. This is the final permutation-sign bridge needed
to turn mixed-pairing factorization into a fixed-time amplitude factorization. -/
theorem relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components
    {E n : ℕ}
    (d : VertexDiagram.EvenBlocks 2 ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) =
      Equiv.Perm.sign
          (legOrderPerm externalTime σ) *
        ∏ B : d.vertexGraph.componentPartition.parts,
          Equiv.Perm.sign
            (legOrderPerm
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B)) := by
  classical
  let fixedShuffle :=
    FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (2 * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (2 * n + E)) (by simp) d.componentLegShuffle
  let globalPerm :=
    legOrderPerm externalTime σ
  let localPerm := fun B : d.vertexGraph.componentPartition.parts =>
    (legOrderPerm
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)).symm
  change Equiv.Perm.sign (fixedShuffle.slotEquiv.symm.trans
    ((Equiv.sigmaCongrRight localPerm).trans (fixedShuffle.slotEquiv.trans globalPerm))) = _
  rw [sign_relative_equiv_trans, Equiv.Perm.sign_sigmaCongrRight]
  simp only [localPerm, globalPerm, Equiv.Perm.sign_symm]

end Combinatorics.VertexDiagram.EvenBlocks
