import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign

set_option linter.style.header false

/-!
# Mixed-time order on graph components

Increasing source and interaction embeddings preserve each local time order,
including the fixed tie break. The component shuffle preserves partner
positions and normalized endpoints. Its relative permutation accounts for
the difference between fixed and mixed orders without choosing statistics.
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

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
      (rightSubtypeSector B.1).card Finset.univ :=
  slotCongrEquiv (Combinatorics.standardSlotEquiv (rightSubtypeSector B.1))
    (d.restrictComponent B)

/-- Vertex weights factor over the standardized connected components in any commutative monoid. -/
theorem vertexWeight_eq_prod_componentOrderedDiagram
    {E n : ℕ} {M : Type*} [CommMonoid M]
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (w : InternalLabel → M) :
    d.vertexWeight w = ∏ B : d.vertexGraph.componentPartition.parts,
      (d.componentOrderedDiagram B).vertexWeight w := by
  simp_rw [componentOrderedDiagram, slotCongrEquiv_vertexWeight]
  let e := d.vertexGraph.componentPartition.rightSubtypeSectorEquiv
  simpa only [vertexWeight, restrictComponent, ofData_vertexLabel, Fintype.prod_sigma] using!
    (Equiv.prod_comp e.symm (fun v => w (d.vertexLabel v))).symm

variable {α : Type*}

/-- External times of one component in its canonical increasing external-slot order. -/
noncomputable def componentExternalTime {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (2 * d.externalPairCount B) → α :=
  Finset.restrictEvenOrder externalTime B.1.toLeft (d.externalSector_card_even B)

/-- Interaction times of one component in canonical increasing local interaction-slot order. -/
noncomputable def componentInteractionTime {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) (σ : Fin n → α)
    (B : d.vertexGraph.componentPartition.parts) :
    Fin (rightSubtypeSector B.1).card → α :=
  σ ∘ fun v => ((rightSubtypeSector B.1).orderIsoOfFin rfl v).1

variable [LinearOrder α]

section Position

variable {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α)

private noncomputable def componentMixedSlotEquiv :
    (Σ B : d.vertexGraph.componentPartition.parts,
      Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))) ≃
      Fin (2 * (r * n + E)) :=
  (Equiv.sigmaCongrRight fun B =>
    (legOrderPerm (r := r)
      (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).symm).trans
    (d.componentLegShuffle.slotEquiv.trans
      (ambientLegPositionEquiv (r := r) externalTime σ).symm)

/-- In mixed-time coordinates, a component leg denotes its original ambient
source or interaction vertex and the same local interaction index. -/
private theorem componentMixedSlotEquiv_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))) :
    componentMixedSlotEquiv d externalTime σ ⟨B, p⟩ =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((rightSubtypeSector B.1).orderIsoOfFin rfl v).1) id)
          (timeOrderedLegEquiv (r := r)
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) := by
  let T := rightSubtypeSector B.1
  apply (ambientLegPositionEquiv (r := r) externalTime σ).injective
  simp only [componentMixedSlotEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.apply_symm_apply, ambientLegPositionEquiv_legPosition]
  change d.componentLegShuffle.slotEquiv ⟨B, (finCongr (by simp)).symm
    (ambientLegPositionEquiv (r := r) (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)⟩ = _
  rw [← singletonBlockUnivEquiv_ambientLegPositionEquiv,
    ← FiniteIndex.singletonBlockCongr_standardize (r := r) (E := d.externalPairCount B) T]
  change d.componentLegShuffle.slotEquiv ⟨B, FiniteIndex.singletonBlockCongr (r := r)
    (E := d.externalPairCount B) (Combinatorics.standardSlotEquiv T).symm _⟩ = _
  generalize ambientLegPositionEquiv (r := r) (d.componentExternalTime externalTime B)
    (d.componentInteractionTime σ B) p = q
  cases q using FiniteIndex.singletonBlock_cases (r := r) (E := d.externalPairCount B)
  · rw [FiniteIndex.singletonBlockCongr_singletonIndex, d.componentLegShuffle_singletonIndex]
    simp only [FiniteIndex.singletonBlockUnivEquiv, FiniteIndex.singletonIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · rw [FiniteIndex.singletonBlockCongr_blockIndex, d.componentLegShuffle_blockIndex]
    simp only [FiniteIndex.singletonBlockUnivEquiv, FiniteIndex.blockIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

/-- The fixed component shuffle reindexed by the local and ambient mixed-time
orders. Increasing source and interaction enumerations preserve each
component's order, including the original-slot tie break. -/
noncomputable def componentMixedPositionShuffle :
    FamilySlotShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))
      (2 * (r * n + E)) where
  slotEquiv := componentMixedSlotEquiv d externalTime σ
  strictMono := fun B a b hab => by
    change componentMixedSlotEquiv d externalTime σ ⟨B, a⟩ <
      componentMixedSlotEquiv d externalTime σ ⟨B, b⟩
    rw [componentMixedSlotEquiv_apply, componentMixedSlotEquiv_apply]
    exact timeOrderedLegPosition_map_strictMono (r := r)
      (fun _ _ h => (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono h)
      (fun _ _ h => ((rightSubtypeSector B.1).orderIsoOfFin rfl).strictMono h)
      externalTime σ hab

/-- The mixed shuffle sends each component-local atomic leg to its ambient
position without changing its represented source or interaction leg. -/
theorem componentMixedPositionShuffle_apply
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))) :
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩ =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map (fun e => ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1)
          (Prod.map (fun v => ((rightSubtypeSector B.1).orderIsoOfFin rfl v).1) id)
          (timeOrderedLegEquiv (r := r)
            (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B) p)) :=
  componentMixedSlotEquiv_apply d externalTime σ B p

/-- Transporting the mixed-time pairing through the component shuffle
preserves each partner. -/
theorem pairingInMixedOrder_partner_componentMixedPositionShuffle
    (B : d.vertexGraph.componentPartition.parts)
    (p : Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))) :
    (d.pairingInMixedOrder externalTime σ).partner
        ((d.componentMixedPositionShuffle externalTime σ).slotEquiv ⟨B, p⟩) =
      (d.componentMixedPositionShuffle externalTime σ).slotEquiv
        ⟨B, ((d.componentOrderedDiagram B).pairingInMixedOrder
          (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).partner p⟩ := by
  rw [componentOrderedDiagram, componentInteractionTime, supportSlotCongr_pairingInMixedOrder _ (d.restrictComponent B)
    (d.componentExternalTime externalTime B) σ]
  simp only [VertexDiagram.EvenBlocks.componentMixedPositionShuffle, componentMixedSlotEquiv,
    Equiv.trans_apply, Equiv.sigmaCongrRight_apply, VertexDiagram.EvenBlocks.pairingInMixedOrder,
    PairingOn.transport_partner, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    componentInteractionTime, d.componentLegShuffle_restrictComponent_partner]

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
    B pr ((d.componentMixedPositionShuffle externalTime σ).strictMono B
      (((d.componentOrderedDiagram B).pairingInMixedOrder
        (d.componentExternalTime externalTime B) (d.componentInteractionTime σ B)).pairs_normalized pr.2))

end Position

/-- Relative permutation from fixed component-local atomic positions to mixed-time component-local
atomic positions. -/
noncomputable def relativeComponentShuffle
    {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Equiv.Perm (Fin (2 * (r * n + E))) :=
  (FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (r * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (r * n + E)) (by simp) d.componentLegShuffle).ambientRelabel
    (d.componentMixedPositionShuffle externalTime σ)

/-- The relative component shuffle sign is the ambient mixed-time ordering sign times the product
of the component-local mixed-time ordering signs. This is the final permutation-sign bridge needed
to turn mixed-pairing factorization into a fixed-time amplitude factorization. -/
theorem relativeComponentShuffle_sign_eq_mixedAtomic_mul_prod_components
    {E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Equiv.Perm.sign (d.relativeComponentShuffle externalTime σ) =
      Equiv.Perm.sign
          (legOrderPerm (r := r) externalTime σ) *
        ∏ B : d.vertexGraph.componentPartition.parts,
          Equiv.Perm.sign
            (legOrderPerm (r := r)
              (d.componentExternalTime externalTime B)
              (d.componentInteractionTime σ B)) := by
  classical
  let fixedShuffle :=
    FamilySlotShuffleTo.castTotalEquiv
      (m := 2 * (r * (Finset.univ : Finset (Fin n)).card + E))
      (n := 2 * (r * n + E)) (by simp) d.componentLegShuffle
  let globalPerm :=
    legOrderPerm (r := r) externalTime σ
  let localPerm := fun B : d.vertexGraph.componentPartition.parts =>
    (legOrderPerm (r := r)
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)).symm
  change Equiv.Perm.sign (fixedShuffle.slotEquiv.symm.trans
    ((Equiv.sigmaCongrRight localPerm).trans (fixedShuffle.slotEquiv.trans globalPerm))) = _
  rw [sign_relative_equiv_trans, Equiv.Perm.sign_sigmaCongrRight]
  simp only [localPerm, globalPerm, Equiv.Perm.sign_symm]

end Combinatorics.VertexDiagram.EvenBlocks
