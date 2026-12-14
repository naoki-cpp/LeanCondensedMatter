import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.VacuumDecomposition
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct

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

/-- Canonical mixed-time leg equivalence for an external support and its ordered quartic
complement. The left coordinate is the standalone mixed-time position; the right coordinate
is the lexicographic vertex/local-leg coordinate. -/
noncomputable def externalInsertionMixedSlotLegSplitting
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    Fin (2 * (2 * T.card + E)) ⊕
      Lex (Σ _ : Fin ((Finset.univ : Finset (Fin n)) \ T).card, Fin 4) ≃
        Fin (2 * (2 * n + E)) :=
  let S := (Finset.univ : Finset (Fin n)) \ T
  let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
    (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  (Equiv.sumCongr localFixed (FiniteIndex.evenBlockLexEquiv 2 S.card).symm).trans
    ((externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)).trans
      (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm)

/-- The increasing vertex order of the vacuum complement gives the exact
ambient mixed-time position of every ordered quartic vacuum leg. -/
theorem externalInsertionSlotLegSplitting_right_orderedMixedPosition
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ)
    (p : Lex (Σ _ : Fin ((Finset.univ : Finset (Fin N)) \ T).card, Fin 4)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let splitting := externalInsertionMixedSlotLegSplitting T externalTime σ
    splitting (Sum.inr p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (Sum.inr
          (⟨(order p.1).1, Finset.mem_univ _⟩, p.2)) := by
  intro S order splitting
  let e := FiniteIndex.evenBlockLexEquiv 2 S.card
  have hp : FiniteIndex.evenBlockEquiv 2 S.card (e.symm p) = (p.1, p.2) :=
    congrArg (fun z : Lex (Σ _ : Fin S.card, Fin 4) => (z.1, z.2))
      (e.apply_symm_apply p)
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  change (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)
    ((externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
      (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr (e.symm p)))) = _
  rw [Equiv.apply_symm_apply, externalInsertionSlotLegSplitting_right_interaction,
    externalInsertionMixedTimeAmbientPositionEquiv_legPosition]
  change externalInsertionInteractionLeg (E := E)
    (⟨(order (FiniteIndex.evenBlockEquiv 2 S.card (e.symm p)).1).1, Finset.mem_univ _⟩)
    (FiniteIndex.evenBlockEquiv 2 S.card (e.symm p)).2 = _
  rw [hp]
  rfl

/-- Every vacuum event contributes an even number of inter-sector inversions,
regardless of the times or order of the other events. -/
theorem externalInsertionMixedSlotLegSplitting_inversions_mod_two
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let split := externalInsertionMixedSlotLegSplitting T externalTime σ
    (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : Lex (Σ _ : Fin S.card, Fin 4),
      if split (Sum.inr j) < split (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S split
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun i _ => ?_
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    (ofLex : Lex (Σ _ : Fin S.card, Fin 4) ≃ (Σ _ : Fin S.card, Fin 4))
    _ ?_ (fun _ => by decide)
  intro x y h
  change x.1 = y.1 at h
  let v := ((S.orderIsoOfFin rfl).toEquiv x.1).1
  let atomic := externalInsertionMixedTimeOrderedAtomicLegEquiv externalTime σ
  let a := atomic (split (Sum.inl i))
  have hx := externalInsertionSlotLegSplitting_right_orderedMixedPosition T externalTime σ x
  have hy := externalInsertionSlotLegSplitting_right_orderedMixedPosition T externalTime σ y
  change split (Sum.inr x) = externalInsertionMixedTimeOrderedAtomicLegPosition
    externalTime σ (Sum.inr (⟨v, Finset.mem_univ v⟩, x.2)) at hx
  change split (Sum.inr y) = externalInsertionMixedTimeOrderedAtomicLegPosition
    externalTime σ (Sum.inr (⟨((S.orderIsoOfFin rfl).toEquiv y.1).1, Finset.mem_univ _⟩, y.2)) at hy
  rw [← h] at hy
  have ha : externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a =
      split (Sum.inl i) := atomic.symm_apply_apply _
  have hne (k : Fin 4) : a ≠ Sum.inr (⟨v, Finset.mem_univ v⟩, k) := by
    intro hEq
    let q : Lex (Σ _ : Fin S.card, Fin 4) := toLex ⟨x.1, k⟩
    have hp := congrArg (externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ) hEq
    have hpos : split (Sum.inr q) = externalInsertionMixedTimeOrderedAtomicLegPosition
        externalTime σ (Sum.inr (⟨v, Finset.mem_univ v⟩, k)) :=
      externalInsertionSlotLegSplitting_right_orderedMixedPosition T externalTime σ q
    rw [ha, ← hpos] at hp
    cases split.injective hp
  change (if split (Sum.inr x) < split (Sum.inl i) then (1 : ℕ) else 0) =
    (if split (Sum.inr y) < split (Sum.inl i) then 1 else 0)
  rw [hx, hy, ← ha]
  change (if externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (Sum.inr (⟨v, Finset.mem_univ v⟩, x.2)) <
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a then (1 : ℕ) else 0) =
    (if externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (Sum.inr (⟨v, Finset.mem_univ v⟩, y.2)) <
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a then 1 else 0)
  have hlt := externalInsertionMixedTimeOrderedAtomicLegPosition_interaction_lt_iff
    externalTime σ v a hne x.2 y.2
  by_cases hp : externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
      (Sum.inr (⟨v, Finset.mem_univ v⟩, x.2)) <
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ a
  · exact (ite_eq_left hp).trans (ite_eq_left (hlt.mp hp)).symm
  · exact (ite_eq_right hp).trans (ite_eq_right (fun hq => hp (hlt.mpr hq))).symm

/-- If the standalone vacuum-only mixed ordering preserves the flattened quartic-leg
order, its embedding into the full mixed-time family also preserves that order.
This separates the local vacuum time-chamber condition from arbitrary external event times. -/
theorem externalInsertionSlotLegSplitting_right_strictMono_of_localOrder
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin N → ℝ) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let f : Fin S.card → Fin N := fun i => (S.orderIsoOfFin rfl i).1
    let splitting := externalInsertionMixedSlotLegSplitting T externalTime σ
    let localPosition : Fin (2 * (2 * S.card)) → Fin (2 * (2 * S.card)) :=
      fun q =>
        externalInsertionMixedTimeOrderedAtomicLegPosition (E := 0)
          (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f)
          (Sum.inr
            (⟨(FiniteIndex.evenBlockEquiv 2 S.card q).1, Finset.mem_univ _⟩,
              (FiniteIndex.evenBlockEquiv 2 S.card q).2))
    StrictMono localPosition →
      StrictMono (fun q : Lex (Σ _ : Fin S.card, Fin 4) => splitting (Sum.inr q)) := by
  intro S f splitting localPosition hlocal
  let e := FiniteIndex.evenBlockLexEquiv 2 S.card
  have he : StrictMono e := FiniteIndex.evenBlockLexEquiv_strictMono 2 S.card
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
      splitting (Sum.inr (e q)) =
        externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
          (orderedExternalInsertionLegMap
            (Fin.elim0 : Fin 0 → Fin (2 * E)) f
            (externalInsertionMixedTimeOrderedAtomicLegEquiv (E := 0)
              (Fin.elim0 : Fin 0 → ℝ) (σ ∘ f) (localPosition q))) := by
    rw [externalInsertionMixedTimeOrderedAtomicLegEquiv_position]
    exact externalInsertionSlotLegSplitting_right_orderedMixedPosition
      T externalTime σ (e q)
  intro p q hpq
  have hflat : e.symm p < e.symm q := by
    apply he.lt_iff_lt.mp
    simpa only [Equiv.apply_symm_apply] using hpq
  have hp := hposition (e.symm p)
  have hq := hposition (e.symm q)
  rw [Equiv.apply_symm_apply] at hp hq
  change splitting (Sum.inr p) < splitting (Sum.inr q)
  rw [hp, hq]
  exact hembed (hlocal hflat)

/-- The left coordinate of the mixed split is the canonical embedding of the
standalone mixed-time leg. -/
theorem externalInsertionMixedSlotLegSplitting_left
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (p : Fin (2 * (2 * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl p) =
      externalInsertionMixedTimeOrderedAtomicLegPosition externalTime σ
        (orderedExternalInsertionLegMap (fun e => e) f
          (externalInsertionMixedTimeOrderedAtomicLegEquiv
            externalTime (σ ∘ f) p)) := by
  intro f
  apply (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).injective
  symm
  simp only [externalInsertionMixedSlotLegSplitting, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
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
    let mixedSplit := externalInsertionMixedSlotLegSplitting T externalTime σ
    (ExternalInsertionDiagram.ofSlotSplit (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit mixedSplit (ext.pairing.transport localFixed)
        (VertexDiagram.orderedDataEquiv order vac).2 := by
  intro S order localFixed mixedSplit
  let e := FiniteIndex.evenBlockLexEquiv 2 S.card
  let slot := externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
  let fixed := externalInsertionMixedTimeAmbientPositionEquiv externalTime σ
  let unflatten := (FiniteIndex.evenBlockFinsetEquiv 2 S).trans
    (Equiv.sigmaEquivProd ↥S (Fin 4)).symm
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin 4) vac.vertexLabel order
  have hr : e.symm.trans unflatten = ordered := by
    apply Equiv.ext
    intro z
    have hz : FiniteIndex.evenBlockEquiv 2 S.card (e.symm z) =
        ((ofLex z).1, (ofLex z).2) :=
      congrArg (fun p : Lex (Σ _ : Fin S.card, Fin 4) => (p.1, p.2))
        (e.apply_symm_apply z)
    change (⟨order (FiniteIndex.evenBlockEquiv 2 S.card (e.symm z)).1,
      (FiniteIndex.evenBlockEquiv 2 S.card (e.symm z)).2⟩ : Σ _ : ↥S, Fin 4) =
        ⟨order (ofLex z).1, (ofLex z).2⟩
    rw [hz]
  let ambient := (externalInsertionDependentSlotLegSplitting (E := E) (Finset.subset_univ T)).trans fixed.symm
  have hs : mixedSplit = (Equiv.sumCongr localFixed ordered).trans ambient := by
    apply Equiv.ext
    intro z
    cases z with
    | inl i => rfl
    | inr j =>
      have hj : ordered j = unflatten (e.symm j) :=
        (congrArg (fun f => f j) hr).symm
      change fixed.symm (slot (Sum.inr (e.symm j))) =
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

/-- The external half of the mixed-time split preserves its own mixed order. -/
theorem externalInsertionLeftMixedPosition_split_strictMono
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl p)) := by
  intro a b hab
  change externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl a) <
    externalInsertionMixedSlotLegSplitting T externalTime σ (Sum.inl b)
  rw [externalInsertionMixedSlotLegSplitting_left T externalTime σ a,
    externalInsertionMixedSlotLegSplitting_left T externalTime σ b]
  exact externalInsertionMixedTimeOrderedAtomicLegPosition_map_strictMono
    (fExternal := fun e => e)
    (fInteraction := fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)
    strictMono_id (T.orderIsoOfFin rfl).strictMono externalTime σ hab

end Common
end SecondQuantization
