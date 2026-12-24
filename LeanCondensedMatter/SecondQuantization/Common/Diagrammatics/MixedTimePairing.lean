import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import Mathlib.Data.Real.Basic
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

set_option linter.style.header false

/-!
# Mixed-time pairings of even-width diagrams

Transport from fixed flattened-leg coordinates to mixed-time atomic order uses
`PairingOn.transport`. Slot relabeling fixes the mixed positions when interaction times
are distinct, even at ties between an interaction and a distinguished external vertex.
-/

namespace SecondQuantization
namespace Common

open Combinatorics
open Combinatorics.VertexDiagram.EvenBlocks (slotCongrEquiv)

variable {ExternalLabel InternalLabel : Type*}

/-- Slot-indexed interaction labels of an external-insertion diagram. -/
def _root_.Combinatorics.VertexDiagram.EvenBlocks.vertexLabelSequence {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n))) :
    Fin n → InternalLabel :=
  fun v => d.vertexLabel ⟨v, Finset.mem_univ v⟩

/-- Transport a diagram pairing from fixed flattened-leg order to mixed-time atomic order. -/
noncomputable def _root_.Combinatorics.VertexDiagram.EvenBlocks.pairingInMixedOrder {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n (Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Pairing (r * n + E) :=
  d.pairing.transport (ambientLegPositionEquiv (r := r) externalTime σ)

/-- The actual permutation of mixed-time atomic *positions* induced by
relabeling the interaction vertices and pulling the interaction times
back along the inverse permutation. Equal-time tie breakers may change
this position permutation, so no monotonicity is asserted here. -/
noncomputable def mixedPositionSlotCongr
    {r E n : ℕ}
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (r * n + E)) ≃ Fin (2 * (r * n + E)) :=
  (ambientLegPositionEquiv (r := r) externalTime σ).trans
    ((FiniteIndex.singletonBlockCongr (r := r) (E := E) e).trans
      (ambientLegPositionEquiv (r := r) externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1)).symm)

/-- At arbitrary time assignments, relabeling interaction vertices transports
the full mixed-time pairing along the induced position equivalence. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.slotCongr_pairingInMixedOrder_eq_transport
    {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (slotCongrEquiv e d).pairingInMixedOrder externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      (d.pairingInMixedOrder externalTime σ).transport
        (mixedPositionSlotCongr (r := r) e externalTime σ).symm := by
  simp only [VertexDiagram.EvenBlocks.pairingInMixedOrder, VertexDiagram.EvenBlocks.slotCongrEquiv_pairing, PairingOn.transport_trans]
  apply congrArg (fun p => d.pairing.transport p)
  refine Equiv.ext fun i => ?_
  simp only [mixedPositionSlotCongr, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The vertex permutation on the concrete `Fin n` index induced by an
equivalence of the full interaction slot set. -/
def interactionSlotPerm
    {n : ℕ}
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n))) : Equiv.Perm (Fin n) :=
  let u := Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)
  u.symm.trans (e.trans u)

/-- On injective interaction-time assignments, the physical
mixed-time position permutation from arbitrary vertex relabeling is
the **identity**. Equal-time coincidences with external insertions
do not change this result, because the tie breaker is external-first.
This bridges sorted-event covariance to actual Wick partner transport. -/
theorem mixedPositionSlotCongr_eq_refl_of_injective
    {r E n : ℕ}
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ) :
    mixedPositionSlotCongr (r := r) e externalTime σ =
      Equiv.refl (Fin (2 * (r * n + E))) := by
  let p := interactionSlotPerm e
  let t := σ ∘ p.symm
  refine Equiv.ext fun i => ?_
  apply (timeOrderedLegEquiv (r := r) externalTime t).injective
  change timeOrderedLegEquiv (r := r) externalTime t
    ((ambientLegPositionEquiv (r := r) externalTime t).symm
      (FiniteIndex.singletonBlockCongr (r := r) (E := E) e
        (ambientLegPositionEquiv (r := r) externalTime σ i))) =
      timeOrderedLegEquiv (r := r) externalTime t i
  conv_rhs => rw [timeOrderedLegEquiv_perm_slots (r := r) externalTime σ hσ p i]
  simp only [ambientLegPositionEquiv, FiniteIndex.singletonBlockCongr,
    FiniteIndex.singletonBlockUnivEquiv,
    Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases timeOrderedLegEquiv (r := r) externalTime σ i with a | ⟨v, l⟩ <;> rfl

/-- The physical mixed-time Wick *pairing itself* is unchanged when
interaction slots are relabeled and their time assignment pulled
back, on every injective interaction-time chamber. This is stronger
than partner-intertwining: the pairing lives on exactly the same
mixed-time atomic position type on both sides. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.slotCongr_pairingInMixedOrder_eq_of_injective
    {r E n : ℕ}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n
      (Finset.univ : Finset (Fin n)))
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (externalTime : Fin (2 * E) → ℝ)
    (σ : Fin n → ℝ) (hσ : Function.Injective σ) :
    (slotCongrEquiv e d).pairingInMixedOrder externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.pairingInMixedOrder externalTime σ := by
  rw [d.slotCongr_pairingInMixedOrder_eq_transport,
    mixedPositionSlotCongr_eq_refl_of_injective (r := r) e externalTime σ hσ]
  ext i
  simp only [PairingOn.transport_partner, Equiv.refl_symm, Equiv.refl_apply]

/-- The canonical external-support reindexing carries exactly the standalone
mixed-time pairing; the original gap positions of the support contribute no
extra pairing transport. No vacuum-free condition is required. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.supportSlotCongr_pairingInMixedOrder
    {ExternalLabel InternalLabel : Type*} {r E N : ℕ}
    (T : Finset (Fin N))
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      standardSlotEquiv T
    let σT : Fin T.card → ℝ :=
      σ ∘ fun i => (T.orderIsoOfFin rfl i).1
    (slotCongrEquiv e d).pairingInMixedOrder externalTime σT =
      d.pairing.transport
        (legOrderPerm (r := r) externalTime σT).symm := by
  intro e σT
  simp only [VertexDiagram.EvenBlocks.pairingInMixedOrder, VertexDiagram.EvenBlocks.slotCongrEquiv_pairing]
  change (d.pairing.transport (FiniteIndex.singletonBlockCongr (r := r) (E := E) e).symm).transport
    (ambientLegPositionEquiv (r := r) externalTime σT) =
      d.pairing.transport
        (legOrderPerm (r := r) externalTime σT).symm
  rw [PairingOn.transport_trans]
  rw [show e = standardSlotEquiv T from rfl,
    FiniteIndex.singletonBlockCongr_standardize (r := r) (E := E) T]
  congr 1

end Common
end SecondQuantization
