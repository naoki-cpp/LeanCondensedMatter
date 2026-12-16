import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.MixedOrderData
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Mixed-order normalized-pair decomposition of external-insertion components

The mixed-position shuffle intertwines ambient and component partner maps. The general
perfect-pairing decomposition identifies local normalized pairs with ambient ones, preserving
the ordered endpoints.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*}

/-- Component-local mixed-order normalized pairs, over all connected components, are equivalent to
the ambient mixed-order normalized pairs. The position equivalence is only the fixed component
shuffle transported through mixed/fixed position equivalences. -/
noncomputable def ExternalInsertionDiagram.componentMixedPairEquiv
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (Σ B : d.vertexGraph.componentPartition.parts,
      ((d.componentOrderedDiagram B).pairingInMixedOrder
        (d.componentExternalTime externalTime B)
        (d.componentInteractionTime σ B)).NormalizedPair) ≃
      (d.pairingInMixedOrder externalTime σ).NormalizedPair :=
  (d.pairingInMixedOrder externalTime σ).normalizedPairSigmaEquiv
    (fun B =>
      (d.componentOrderedDiagram B).pairingInMixedOrder
        (d.componentExternalTime externalTime B)
        (d.componentInteractionTime σ B))
    (d.componentMixedPositionShuffle externalTime σ).slotEquiv
    (fun B p => by
      simpa only [ExternalInsertionDiagram.componentMixedPositionShuffle_slotEquiv_apply] using
        d.pairingInMixedOrder_partner_componentMixedPosition externalTime σ B p)

/-- The all-component mixed pair equivalence maps a local normalized pair by applying
`componentMixedPosition` to its two endpoints. -/
@[simp]
theorem ExternalInsertionDiagram.componentMixedPairEquiv_apply
    {E n : ℕ}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (B : d.vertexGraph.componentPartition.parts)
    (pr : ((d.componentOrderedDiagram B).pairingInMixedOrder
      (d.componentExternalTime externalTime B)
      (d.componentInteractionTime σ B)).NormalizedPair) :
    (d.componentMixedPairEquiv externalTime σ ⟨B, pr⟩).1 =
      (d.componentMixedPosition externalTime σ B pr.1.1,
        d.componentMixedPosition externalTime σ B pr.1.2) := by
  rw [← d.componentMixedPositionShuffle_slotEquiv_apply externalTime σ B pr.1.1,
    ← d.componentMixedPositionShuffle_slotEquiv_apply externalTime σ B pr.1.2]
  unfold ExternalInsertionDiagram.componentMixedPairEquiv
  apply Combinatorics.PairingOn.normalizedPairSigmaEquiv_apply_of_strictMono
  exact (d.componentMixedPositionShuffle externalTime σ).strictMono

end Common
end SecondQuantization
