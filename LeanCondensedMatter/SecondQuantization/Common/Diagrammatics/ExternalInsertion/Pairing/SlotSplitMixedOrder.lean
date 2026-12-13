import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SlotLegSplitting
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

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

/-- Reassemble the mixed-time pairing using the external half's own mixed-time positions
and the vacuum half's dependent ordered legs. -/
theorem externalInsertionOfSlotSplit_pairingInMixedOrder_eq_ofSplit_mixedExternal
    {E n : ℕ} (T : Finset (Fin n))
    (ext : ExternalInsertionDiagram ExternalLabel InternalLabel E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin 4)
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
    let mixedSplit :=
      (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split
    let e : Fin (2 * (2 * S.card)) ≃ Lex (Σ _ : Fin S.card, Fin 4) :=
      (FiniteIndex.evenBlockEquiv 2 S.card).trans
        ((Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm.trans toLex)
    let depSplit :=
      (Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E)))) e.symm).trans mixedSplit
    (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit depSplit (ext.pairing.transport localFixed)
        (VertexDiagram.orderedDataEquiv order vac).2 := by
  intro S order localFixed split mixedSplit e depSplit
  let slot := externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
  let fixed := externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
  let right := e.symm.trans (FiniteIndex.evenBlockReindex 2 S order)
  let unflatten := (FiniteIndex.evenBlockFinsetEquiv 2 S).trans
    (Equiv.sigmaEquivProd ↥S (Fin 4)).symm
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin 4) vac.vertexLabel order
  have hr : right.trans unflatten = ordered := by
    apply Equiv.ext
    intro z
    suffices h :
        ((FiniteIndex.evenBlockFinsetEquiv 2 (Finset.univ \ T))
          ((FiniteIndex.evenBlockFinsetEquiv 2 S).symm (order (ofLex z).1, (ofLex z).2))).1 =
            order (ofLex z).1 ∧
        ((FiniteIndex.evenBlockFinsetEquiv 2 (Finset.univ \ T))
          ((FiniteIndex.evenBlockFinsetEquiv 2 S).symm (order (ofLex z).1, (ofLex z).2))).2 =
            (ofLex z).2 by
      simpa [right, e, FiniteIndex.evenBlockReindex, VertexDiagram.orderedLegEquiv, unflatten, ordered] using h
    have hz := (FiniteIndex.evenBlockFinsetEquiv 2 S).apply_symm_apply
      (order (ofLex z).1, (ofLex z).2)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  let ambient := (externalInsertionDependentSlotLegSplitting (E := E) (Finset.subset_univ T)).trans fixed.symm
  have hs : depSplit = (Equiv.sumCongr localFixed ordered).trans ambient := by
    apply Equiv.ext
    intro z
    cases z with
    | inl i => rfl
    | inr j =>
      have hj : ordered j = unflatten (right j) :=
        (congrArg (fun f => f j) hr).symm
      change fixed.symm (slot (Sum.inr (right j))) =
        fixed.symm (slot (Sum.inr (unflatten.symm (ordered j))))
      rw [hj, Equiv.symm_apply_apply]
  simp only [ExternalInsertionDiagram.pairingInMixedOrder, ExternalInsertionDiagram.ofSlotSplit_pairing]
  change (PairingOn.ofSplit (externalInsertionDependentSlotLegSplitting (E := E)
    (Finset.subset_univ T)) ext.pairing vac.pairing).transport fixed = _
  calc
    _ = PairingOn.ofSplit ambient ext.pairing vac.pairing := by
      rw [PairingOn.ofSplit, PairingOn.transport_trans]
      rfl
    _ = PairingOn.ofSplit ((Equiv.sumCongr localFixed ordered).trans ambient)
          (ext.pairing.transport localFixed) (vac.pairing.transport ordered) :=
      (PairingOn.ofSplit_reindex ambient ext.pairing vac.pairing localFixed ordered).symm
    _ = _ := by
      rw [← hs]
      rfl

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
