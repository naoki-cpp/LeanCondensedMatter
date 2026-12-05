import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SlotLegSplitting
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic

set_option linter.style.header false

/-!
# Mixed-time coherence of slot-split external-insertion diagrams

The slot partition and diagram reconstruction are independent of event times. This module relates
their legs and pairings to mixed-time positions and the increasing vertex order of the vacuum
complement. Order preservation retains its explicit local vacuum ordering hypothesis.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- The increasing vertex order of the vacuum complement gives the exact
ambient mixed-time position of every ordered quartic vacuum leg. -/
theorem externalInsertionSlotLegSplitting_right_orderedMixedPosition
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ)
    (p : Fin (2 * (2 * ((Finset.univ : Finset (Fin N)) \ T).card))) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let splitting :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    splitting (Sum.inr p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.inr
          (⟨(order (FiniteIndex.evenBlockEquiv 2 S.card p).1).1, Finset.mem_univ _⟩,
            (FiniteIndex.evenBlockEquiv 2 S.card p).2)) := by
  intro S order splitting
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  change (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)
      ((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
          (Sum.inr ((FiniteIndex.evenBlockFinsetEquiv 2 S).symm
            (order (FiniteIndex.evenBlockEquiv 2 S.card p).1,
              (FiniteIndex.evenBlockEquiv 2 S.card p).2))))) = _
  rw [Equiv.apply_symm_apply, externalInsertionSlotLegSplitting_right_interaction,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]

/-- If the standalone vacuum-only mixed ordering preserves the flattened quartic-leg
order, its embedding into the full mixed-time family also preserves that order.
This separates the local vacuum time-chamber condition from arbitrary external event times. -/
theorem externalInsertionSlotLegSplitting_right_strictMono_of_localOrder
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin N := fun i => (S.orderIsoOfFin rfl i).1
    let splitting :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    let localPosition : Fin (2 * (2 * S.card)) → Fin (2 * (2 * S.card)) :=
      fun q =>
        externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0)
          (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
          (Sum.inr
            (⟨(FiniteIndex.evenBlockEquiv 2 S.card q).1, Finset.mem_univ _⟩,
              (FiniteIndex.evenBlockEquiv 2 S.card q).2))
    StrictMono localPosition →
      StrictMono (fun q : Fin (2 * (2 * S.card)) => splitting (Sum.inr q)) := by
  intro S order f splitting localPosition hlocal
  have hzero :
      externalTime ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
        (Fin.elim0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hembed :=
    externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
      (E₁ := 0) (E₂ := E) (m := S.card) (n := N)
      (fExternal := (Fin.elim0 : Fin 0 → Fin (2 * E)))
      (fInteraction := f)
      (fun a _ _ => a.elim0)
      (S.orderIsoOfFin rfl).strictMono externalTime σ
  simp only [hzero, Nat.add_zero] at hembed
  have hposition (q : Fin (2 * (2 * S.card))) :
      splitting (Sum.inr q) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap
            (Fin.elim0 : Fin 0 → Fin (2 * E)) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) (localPosition q))) := by
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    exact externalInsertionSlotLegSplitting_right_orderedMixedPosition
      T externalTime σ q
  intro p q hpq
  change splitting (Sum.inr p) < splitting (Sum.inr q)
  rw [hposition p, hposition q]
  exact hembed (hlocal hpq)

/-- Compare the incident-vertex flat coordinates with the canonical ordered data
before specializing the vertex set to a slot complement. -/
private theorem flatPairing_transport_eq_pairingInOrder
    {Label : Type*} {S : Finset (Fin N)} {k : ℕ}
    (d : QuarticDiagram Label N S) (order : Fin k ≃ ↥S) :
    d.flatPairing.transport (FiniteIndex.evenBlockReindex 2 S order) = d.pairingInOrder order := by
  change d.flatPairing.transport (FiniteIndex.evenBlockReindex 2 S order) =
    (d.pairing.transport (VertexDiagram.orderedLegEquiv (Leg := fun _ : Label => Fin 4)
      d.vertexLabel order)).transport
      ((FiniteIndex.evenBlockEquiv 2 k).trans ((Equiv.sigmaEquivProd (Fin k) (Fin 4)).symm.trans toLex))
  rw [QuarticDiagram.flatPairing, PairingOn.transport_trans, PairingOn.transport_trans]
  apply congrArg d.pairing.transport
  apply Equiv.ext
  intro p
  simp [FiniteIndex.evenBlockReindex, VertexDiagram.orderedLegEquiv]

/-- Reassembling with the vacuum pairing transported to the increasing
complementary vertex order gives the same actual mixed-time pairing.

The right leg of the splitting is reindexed via FiniteIndex.evenBlockReindex;
the intrinsic quartic vertex enumeration need not agree with orderIsoOfFin. -/
theorem ExternalInsertionDiagram.ofSlotSplit_pairingInMixedOrder_eq_ofSplit_orderedVacuum
    {ExternalLabel InternalLabel : Type*} {E N : ℕ} (T : Finset (Fin N))
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E N T)
    (vac : QuarticDiagram InternalLabel N
      ((Finset.univ : Finset (Fin N)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let splitting :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit splitting ext.pairing (vac.pairingInOrder order) := by
  intro S order splitting
  let slot := externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
  let fixed := externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
  let leg := FiniteIndex.evenBlockReindex 2 S order
  let ambient := slot.trans fixed.symm
  change (PairingOn.ofSplit slot ext.pairing vac.flatPairing).transport fixed =
    PairingOn.ofSplit splitting ext.pairing (vac.pairingInOrder order)
  calc
    _ = PairingOn.ofSplit ambient ext.pairing vac.flatPairing := by
      rw [PairingOn.ofSplit, PairingOn.transport_trans]
      rfl
    _ = PairingOn.ofSplit splitting ext.pairing (vac.flatPairing.transport leg) :=
      (PairingOn.ofSplit_reindex ambient ext.pairing vac.flatPairing
        (Equiv.refl (Fin (2 * (2 * T.card + E)))) leg).symm
    _ = _ := congrArg (PairingOn.ofSplit splitting ext.pairing)
      (flatPairing_transport_eq_pairingInOrder vac order)

/-- The external-half mixed-position embedding preserves mixed time order, because
the support slots have been enumerated increasingly. -/
theorem externalInsertionLeftMixedPosition_strictMono
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (fun e => e)
          (fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            externalTime (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1) p))) := by
  apply externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
  · exact strictMono_id
  · exact (T.orderIsoOfFin rfl).strictMono

/-- The mixed-position embedding of the external half is the mixed-order image
of the actual left leg of the assembled slot splitting. -/
theorem externalInsertionLeftMixedPosition_fixed
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
        (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun e => e) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv
              externalTime (σ ∘ f) p))) =
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inl ((externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm p)) := by
  intro f
  let leg := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime (σ ∘ f) p
  have hcast := congrArg Equiv.symm (externalInsertionLegCongr_standardize (E := E) T)
  have hfixed := congrArg
    (fun e => e ((externalInsertionLegEquiv E
      (Finset.univ : Finset (Fin T.card))).symm leg)) hcast
  change _ = (externalInsertionStandardToMixedAtomicPositionEquiv
    externalTime (σ ∘ f)).symm p at hfixed
  rw [← hfixed, ← externalInsertionLegCongr_symm,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]
  simp only [externalInsertionLegCongr, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (externalInsertionLegEquiv E (Finset.univ : Finset (Fin n))).symm
      (orderedExternalInsertionLegMap (fun e => e) f leg) =
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
      (Sum.inl ((externalInsertionLegEquiv E T).symm
        ((Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
          ((standardSlotEquiv T).symm.prodCongr (Equiv.refl (Fin 4)))) leg)))
  cases leg with
  | inl e =>
      exact (externalInsertionSlotLegSplitting_external (Finset.subset_univ T) e).symm
  | inr v =>
      rcases v with ⟨v, l⟩
      exact (externalInsertionSlotLegSplitting_left_interaction (E := E)
        (Finset.subset_univ T) (T.orderIsoOfFin rfl v.1) l).symm

/-- Express the assembled mixed-time pairing using the external half's own
mixed-time positions. The local pairing and its position splitting are reindexed together. -/
theorem externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E n T)
    (vac : QuarticDiagram InternalLabel n
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit
        ((Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split)
        (ext.pairing.transport localFixed) (vac.pairingInOrder order) := by
  intro S order localFixed split
  calc
    _ = PairingOn.ofSplit split ext.pairing (vac.pairingInOrder order) :=
      ExternalInsertionDiagram.ofSlotSplit_pairingInMixedOrder_eq_ofSplit_orderedVacuum
        T ext vac externalTime σ
    _ = _ := (PairingOn.ofSplit_reindex split ext.pairing
      (vac.pairingInOrder order) localFixed
      (Equiv.refl (Fin (2 * (2 * S.card))))).symm

/-- The external half of the reindexed mixed-time slot splitting is strictly
increasing. This does not assert that the original flattened external order is
preserved by the physical time ordering. -/
theorem externalInsertionLeftMixedPosition_split_strictMono
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (FiniteIndex.evenBlockReindex 2 S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      ((Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split)
        (Sum.inl p)) := by
  intro S order localFixed split
  have hposition (p : Fin (2 * (2 * T.card + E))) :
      ((Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split)
          (Sum.inl p) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap (fun e => e)
            (fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)
            (externalInsertionMixedTimeOrderedAtomicLegEquiv
              externalTime
              (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1) p)) := by
    apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
    simpa only [split, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, Equiv.apply_symm_apply] using
        (externalInsertionLeftMixedPosition_fixed T externalTime σ p).symm
  intro a b hab
  dsimp only
  rw [hposition a, hposition b]
  exact (externalInsertionLeftMixedPosition_strictMono T externalTime σ) hab


end Common
end SecondQuantization
