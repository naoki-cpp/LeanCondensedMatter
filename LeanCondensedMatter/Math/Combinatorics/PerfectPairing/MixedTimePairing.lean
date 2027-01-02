import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlocks

set_option linter.style.header false

/-!
# Mixed-time pairings of even-width diagrams

For timestamps in any linear order, `PairingOn.transport` moves pairings from fixed
flattened-leg coordinates to mixed-time atomic order. Slot relabeling fixes the mixed positions when interaction times
are distinct, even at ties between an interaction and a distinguished external vertex.
-/

namespace Combinatorics

open Combinatorics.VertexDiagram.EvenBlocks (slotCongrEquiv slotLegEquiv blockLegEquiv)

variable {ExternalLabel InternalLabel : Type*}
variable {α : Type*} [LinearOrder α]

/-- Slot-indexed interaction labels of an external-insertion diagram. -/
def VertexDiagram.EvenBlocks.vertexLabelSequence {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) :
    Fin n → InternalLabel :=
  fun v => d.vertexLabel ⟨v, Finset.mem_univ v⟩

/-- Transport a diagram pairing from fixed flattened-leg order to mixed-time atomic order. -/
noncomputable def VertexDiagram.EvenBlocks.pairingInMixedOrder {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Pairing (r * n + E) :=
  d.pairing.transport (ambientLegPositionEquiv (r := r) externalTime σ)

/-- The physical mixed-time Wick *pairing itself* is unchanged when
interaction slots are relabeled and their time assignment pulled
back, on every injective interaction-time chamber. This is stronger
than partner-intertwining: the pairing lives on exactly the same
mixed-time atomic position type on both sides. -/
theorem VertexDiagram.EvenBlocks.slotCongr_pairingInMixedOrder_eq_of_injective
    {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → α)
    (σ : Fin n → α) (hσ : Function.Injective σ) :
    (slotCongrEquiv e d).pairingInMixedOrder externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.pairingInMixedOrder externalTime σ := by
  let u := Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)
  let a := blockLegEquiv (r := r) E (Finset.univ : Finset (Fin n))
  change ((d.2.transport (slotLegEquiv (r := r) (E := E) e).symm).transport a).transport
    (ambientLegPositionEquiv (r := r) externalTime (σ ∘ (u.permCongr e).symm)) =
      (d.2.transport a).transport (ambientLegPositionEquiv (r := r) externalTime σ)
  simp only [PairingOn.transport_trans]
  apply congrArg (fun p => d.2.transport p)
  refine Equiv.ext fun i => ?_
  simp only [a, blockLegEquiv, ambientLegPositionEquiv, FiniteIndex.singletonBlockUnivEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_eq, timeOrderedLegEquiv_perm_slots _ _ hσ]
  rcases timeOrderedLegEquiv (r := r) externalTime σ i with x | ⟨v, l⟩ <;> rfl

/-- The canonical external-support reindexing carries exactly the standalone
mixed-time pairing; the original gap positions of the support contribute no
extra pairing transport. No vacuum-free condition is required. -/
theorem VertexDiagram.EvenBlocks.supportSlotCongr_pairingInMixedOrder
    {ExternalLabel InternalLabel : Type*} {r E N : ℕ}
    (T : Finset (Fin N))
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (externalTime : Fin (2 * E) → α) (σ : Fin N → α) :
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      standardSlotEquiv T rfl
    let σT : Fin T.card → α :=
      σ ∘ fun i => (T.orderIsoOfFin rfl i).1
    (slotCongrEquiv e d).pairingInMixedOrder externalTime σT =
      d.pairing.transport
        (legOrderPerm (r := r) externalTime σT).symm := by
  intro e σT
  change ((d.2.transport (slotLegEquiv (r := r) (E := E) e).symm).transport
    (blockLegEquiv (r := r) E Finset.univ)).transport
      (ambientLegPositionEquiv (r := r) externalTime σT) =
    (d.2.transport (blockLegEquiv (r := r) E T)).transport (legOrderPerm (r := r) externalTime σT).symm
  simp only [PairingOn.transport_trans]
  apply congrArg (fun p => d.2.transport p)
  refine Equiv.ext fun i => ?_
  simp only [blockLegEquiv, ambientLegPositionEquiv, FiniteIndex.singletonBlockUnivEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply, legOrderPerm_symm_apply T]
  rcases timeOrderedLegEquiv (r := r) externalTime σT i with x | ⟨v, l⟩ <;> rfl

end Combinatorics
