import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.ExternalSupportFiber
import Mathlib.Data.Set.PowersetCard
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

set_option linter.style.header false

/-!
# Standardizing vacuum-free external support and the complementary vacuum slots

An external-support fiber whose left slot set has cardinality `m` is carried to
a vacuum-free external diagram over `Fin m`. Its quartic complement is encoded by
the existing ordered quartic diagram equivalence over `Fin k`. Both coordinates
use the increasing slot enumerations; external insertion labels are unchanged.
Multiple externally supported components remain allowed. The mixed-order pairing is preserved
under canonical support reindexing.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N M : ℕ}
  {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- Restrict interaction-slot relabeling to diagrams without purely vacuum components. -/
noncomputable def ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E M U //
      HasNoVacuumComponent d.vertexGraph} :=
  Equiv.subtypeEquiv (ExternalInsertionDiagram.slotCongrEquiv (E := E) e)
    (fun d => (hasNoVacuumComponent_congr_iff
      (d.slotCongrVertexGraphIso (M := M) e) (Equiv.refl (Fin (2 * E))) e
      (fun _ => rfl) (fun _ => rfl)).symm)

/-- The entire fiber of **vacuum-free physical Wick diagrams** over a
fixed external-component partition is preserved bijectively by an
arbitrary interaction-slot relabeling. The external partition is not
reindexed, and vacuum-freeness follows from the actual graph
isomorphism. Thus a physical fixed-partition diagram sum may be
reindexed without inserting extra owner or shuffle multiplicities. -/
noncomputable def ExternalInsertionDiagram.fixedPartitionVacuumFreeSlotCongrEquiv
    (e : ↥T ≃ ↥U)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E M U //
        HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} :=
  Equiv.subtypeEquiv (ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (E := E) e) (fun d => by
    change externalComponentPartition d.1.vertexGraph = π ↔
      externalComponentPartition (d.1.slotCongr (M := M) e).vertexGraph = π
    rw [d.1.slotCongr_externalComponentPartition (M := M) e])

/-- Canonically enumerate the interaction slots of a vacuum-free external diagram.
External insertion labels are not reordered. -/
noncomputable def ExternalInsertionDiagram.standardizeVacuumFree
    (T : Finset (Fin N)) {m : ℕ} (h : T.card = m) :
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T //
      HasNoVacuumComponent d.vertexGraph} ≃
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel E m
        (Finset.univ : Finset (Fin m)) //
      HasNoVacuumComponent d.vertexGraph} :=
  ExternalInsertionDiagram.vacuumFreeSlotCongrEquiv
    (standardSlotEquivOfCardEq T h)

/-- The increasing support-slot standardization preserves the actual flattened
leg positions. Neither the external legs nor the internal four-leg blocks are
permuted within their sectors. -/
theorem externalInsertionLegCongr_standardize
    (T : Finset (Fin N)) :
    externalInsertionLegCongr (E := E)
      (standardSlotEquiv T) =
      finCongr (by simp) := by
  classical
  apply Equiv.ext
  intro p
  obtain ⟨x, rfl⟩ := (externalInsertionLegEquiv E T).symm.surjective p
  cases x with
  | inl e =>
      change externalInsertionLegCongr (E := E) (standardSlotEquiv T)
        (externalInsertionExternalLeg E T e) = _
      rw [externalInsertionLegCongr_externalLeg]
      apply Fin.ext
      change (externalInsertionExternalLeg E
          (Finset.univ : Finset (Fin T.card)) e).val =
        (Fin.cast rfl (externalInsertionExternalLeg E T e)).val
      simp only [Fin.val_cast, externalInsertionExternalLeg_val]
  | inr vl =>
      rcases vl with ⟨v, l⟩
      change externalInsertionLegCongr (E := E) (standardSlotEquiv T)
        (externalInsertionInteractionLeg (E := E) v l) = _
      rw [externalInsertionLegCongr_interactionLeg]
      let vFin : Fin T.card := (T.orderIsoOfFin rfl).symm v
      apply Fin.ext
      change (externalInsertionInteractionLeg (E := E)
          (⟨vFin, Finset.mem_univ vFin⟩ :
            ↥(Finset.univ : Finset (Fin T.card))) l).val =
        (Fin.cast rfl (externalInsertionInteractionLeg (E := E) v l)).val
      simp only [Fin.val_cast, externalInsertionInteractionLeg_val]
      rw [Combinatorics.univ_orderIsoOfFin_symm_val]

/-- Standardize both halves of a shuffle fiber: vacuum-free external insertions and
ordered quartic vacuum data. The vacuum complement uses the canonical quartic API. -/
noncomputable def ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
    {m k : ℕ} (shuffle : SlotShuffle m k) :
    ({ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
        ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots)) ≃
    ({ext : ExternalInsertionDiagram ExternalLabel InternalLabel E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin 4) k) :=
  Equiv.prodCongr
    (ExternalInsertionDiagram.standardizeVacuumFree
      shuffle.leftSlots (show shuffle.leftSlots.card = m by simp))
    (Combinatorics.VertexDiagram.orderedDataEquiv shuffle.sdiffLeftSlotsOrderEquiv)


/-- The canonical external-support reindexing carries exactly the standalone
mixed-time pairing; the original gap positions of the support contribute no
extra pairing transport. No vacuum-free condition is required. -/
theorem ExternalInsertionDiagram.supportSlotCongr_pairingInMixedOrder
    {ExternalLabel InternalLabel : Type*} {E N : ℕ}
    (T : Finset (Fin N))
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let e : ↥T ≃ ↥(Finset.univ : Finset (Fin T.card)) :=
      standardSlotEquiv T
    let σT : Fin T.card → ℝ :=
      σ ∘ fun i => (T.orderIsoOfFin rfl i).1
    (d.slotCongr e).pairingInMixedOrder externalTime σT =
      d.pairing.transport
        (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σT).symm := by
  intro e σT
  simp only [ExternalInsertionDiagram.pairingInMixedOrder, ExternalInsertionDiagram.slotCongr,
    ExternalInsertionDiagram.ofData_pairing]
  change (d.pairing.transport (externalInsertionLegCongr (E := E) e).symm).transport
    (externalInsertionMixedTimeAmbientPositionEquiv externalTime σT) =
      d.pairing.transport
        (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σT).symm
  rw [PairingOn.transport_trans]
  rw [show e = standardSlotEquiv T from rfl,
    externalInsertionLegCongr_standardize (E := E) T]
  congr 1


/-! ## Standardized sums over support fibers -/

open Classical in
/-- Reindex a fixed-cardinality external-support sum by shuffles and standardized,
shuffle-independent diagram data. -/
theorem ExternalInsertionDiagram.sum_leftSlotSet_standardizedSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    {E m k : ℕ} {R : Type*} [AddCommMonoid R]
    (F : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
      (Finset.univ : Finset (Fin (m + k))) → R) :
    (∑ T : Set.powersetCard (Fin (m + k)) m,
      ∑ p : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          T.1 // HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ T.1),
        F ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ T.1)).symm p).1) =
      ∑ shuffle : SlotShuffle m k,
        ∑ q : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E m
              (Finset.univ : Finset (Fin m)) //
              HasNoVacuumComponent ext.vertexGraph} ×
            Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin 4) k,
          F ((ExternalInsertionDiagram.externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
              ((ExternalInsertionDiagram.standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1 := by
  classical
  rw [sum_leftSlotSet]
  change
    (∑ shuffle : SlotShuffle m k,
      ∑ p : {ext : ExternalInsertionDiagram ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
          ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots),
        F ((ExternalInsertionDiagram.externalSupportFiberEquiv
            (Finset.subset_univ shuffle.leftSlots)).symm p).1) = _
  apply Finset.sum_congr rfl
  intro shuffle _
  exact (Equiv.sum_comp
    (ExternalInsertionDiagram.standardizedSupportFiberDataEquiv (E := E) shuffle).symm
    (fun p => F ((ExternalInsertionDiagram.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p).1)).symm

end Common
end SecondQuantization
