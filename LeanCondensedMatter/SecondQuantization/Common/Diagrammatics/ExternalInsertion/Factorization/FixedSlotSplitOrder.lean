import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SlotLegSplitting
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct

set_option linter.style.header false

/-!
# Fixed-order structure of the external/vacuum leg split

The external-support and complementary vacuum legs embed into the fixed ambient leg order.
The embeddings preserve the natural order in each sector. For four-legged interaction
vertices, the inter-sector fixed-order inversion count is even.

These lemmas describe the coordinate splitting itself, independently of vertex labels,
Wick pairings, mixed times, and particle statistics. Mixed-time permutation sign
factorization belongs to `Factorization.SlotSplitMixedSign`.
-/

namespace SecondQuantization
namespace Common

open Combinatorics
/-- The external-support side of the canonical fixed slot splitting preserves the
flattened order: external legs stay first, and the increasing support vertices retain
the order of their four local legs. -/
theorem externalInsertionSlotLegSplitting_left_strictMono
    {E N : ℕ} (T : Finset (Fin N)) :
    StrictMono (fun p : Fin (2 * (2 * T.card + E)) =>
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inl p)) := by
  refine externalInsertionLegMap_strictMono
    (E := E) (E' := E) (T := T) (S := (Finset.univ : Finset (Fin N)))
    (Finset.subset_univ T) _ id (fun _ _ h => h) ?_ ?_
  · intro e
    exact externalInsertionSlotLegSplitting_external (E := E) (Finset.subset_univ T) e
  · intro v l
    exact externalInsertionSlotLegSplitting_left_interaction (E := E)
      (Finset.subset_univ T) v l

/-- A sorted vacuum leg, inserted into the full fixed-order array, occupies
the interaction-leg position of its original vertex. -/
private theorem externalInsertionSlotLegSplitting_fixedRight_apply
    {E N : ℕ} (T : Finset (Fin N))
    (v : Fin ((Finset.univ : Finset (Fin N)) \ T).card) (l : Fin 4) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr (FiniteIndex.evenBlockReindex 2 S order
          ((FiniteIndex.evenBlockEquiv 2 S.card).symm (v, l)))) =
      externalInsertionInteractionLeg (E := E)
        (⟨(order v).1, Finset.mem_univ _⟩ :
          ↥(Finset.univ : Finset (Fin N))) l := by
  intro S order
  have hleg :
      FiniteIndex.evenBlockReindex 2 S order
          ((FiniteIndex.evenBlockEquiv 2 S.card).symm (v, l)) =
        (FiniteIndex.evenBlockFinsetEquiv 2 S).symm (order v, l) := by
    simp [FiniteIndex.evenBlockReindex]
  rw [hleg]
  exact externalInsertionSlotLegSplitting_right_interaction
    (E := E) (Finset.subset_univ T) (order v) l

/-- The canonically ordered vacuum-sector legs retain their flat order when inserted
into the ambient fixed-order external-insertion leg array. -/
theorem externalInsertionSlotLegSplitting_orderedRight_strictMono
    {E N : ℕ} (T : Finset (Fin N)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    StrictMono (fun p : Fin (2 * (2 * S.card)) =>
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr (FiniteIndex.evenBlockReindex 2 S order p))) := by
  intro S order p q hpq
  obtain ⟨⟨v, l⟩, rfl⟩ := (FiniteIndex.evenBlockEquiv 2 S.card).symm.surjective p
  obtain ⟨⟨w, k⟩, rfl⟩ := (FiniteIndex.evenBlockEquiv 2 S.card).symm.surjective q
  have hlex : v < w ∨ (v = w ∧ l < k) := by
    have h := (FiniteIndex.blockEquiv_lt_iff
      (show 2 * (2 * S.card) = S.card * 4 by omega)
      ((FiniteIndex.evenBlockEquiv 2 S.card).symm (v, l))
      ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, k))).mp hpq
    simpa only [FiniteIndex.evenBlockEquiv, Equiv.apply_symm_apply] using h
  calc
    _ = externalInsertionInteractionLeg (E := E)
        (⟨(order v).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) l :=
      externalInsertionSlotLegSplitting_fixedRight_apply (E := E) T v l
    _ < externalInsertionInteractionLeg (E := E)
        (⟨(order w).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) k := by
      rw [externalInsertionInteractionLeg_lt_iff]
      rcases hlex with hv | ⟨h, hl⟩
      · exact Or.inl ((S.orderIsoOfFin rfl).strictMono hv)
      · subst w
        exact Or.inr ⟨rfl, hl⟩
    _ = _ := (externalInsertionSlotLegSplitting_fixedRight_apply (E := E) T w k).symm

/-- A vacuum interaction leg precedes a support interaction leg precisely when
its ambient vertex precedes the support vertex; local quartic indices do not matter. -/
private theorem externalInsertionSlotLegSplitting_fixedRight_lt_leftInteraction_iff
    {E N : ℕ} (T : Finset (Fin N))
    (v : ↥T) (l : Fin 4)
    (w : Fin ((Finset.univ : Finset (Fin N)) \ T).card) (k : Fin 4) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr (FiniteIndex.evenBlockReindex 2 S order
          ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, k)))) <
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inl (externalInsertionInteractionLeg (E := E) v l)) ↔
      (order w).1 < v.1 := by
  intro S order
  rw [externalInsertionSlotLegSplitting_fixedRight_apply]
  unfold externalInsertionInteractionLeg
  rw [externalInsertionSlotLegSplitting_left_interaction]
  change externalInsertionInteractionLeg (E := E)
      (⟨(order w).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) k <
    externalInsertionInteractionLeg (E := E)
      (⟨v.1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) l ↔
    (order w).1 < v.1
  rw [externalInsertionInteractionLeg_lt_iff]
  have hne : (order w).1 ≠ v.1 := by
    intro h
    have hw : (order w).1 ∉ T := (Finset.mem_sdiff.mp (order w).2).2
    exact hw (h.symm ▸ v.2)
  have hne' :
      (⟨(order w).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) ≠
        ⟨v.1, Finset.mem_univ _⟩ := fun h => hne (congrArg Subtype.val h)
  simp only [hne', false_and, or_false]
  rfl

/-- The canonical support/vacuum split has an even fixed-order inter-sector
inversion count: each vacuum vertex contributes four indistinguishable comparisons
against any given support leg, and vacuum legs never precede external legs. -/
theorem externalInsertionSlotLegSplitting_fixedInversionCount_mod_two_eq_zero
    {E N : ℕ} (T : Finset (Fin N)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    (∑ i : Fin (2 * (2 * T.card + E)),
      ∑ j : Fin (2 * (2 * S.card)),
        if externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
              (Sum.inr (FiniteIndex.evenBlockReindex 2 S order j)) <
            externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
              (Sum.inl i)
          then 1 else 0) % 2 = 0 := by
  classical
  intro S order
  apply Nat.mod_eq_zero_of_dvd
  rw [← Equiv.sum_comp (externalInsertionLegEquiv E T).symm]
  refine Finset.dvd_sum fun leg _ => ?_
  rw [← Equiv.sum_comp (FiniteIndex.evenBlockEquiv 2 S.card).symm]
  cases leg with
  | inl e =>
      apply Finset.dvd_sum
      rintro ⟨w, k⟩ _
      rw [externalInsertionSlotLegSplitting_fixedRight_apply,
        externalInsertionSlotLegSplitting_external]
      have hlt : ¬ externalInsertionInteractionLeg (E := E)
          (⟨(order w).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) k <
          (externalInsertionLegEquiv E (Finset.univ : Finset (Fin N))).symm (Sum.inl e) :=
        not_lt_of_ge (le_of_lt (externalInsertionExternalLeg_lt_interactionLeg e
          (⟨(order w).1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin N))) k))
      rw [ite_eq_right hlt]
      exact dvd_zero 2
  | inr vl =>
      rcases vl with ⟨v, l⟩
      have hdiv := Fintype.dvd_sum_equiv_sigma_of_dvd_card (d := 2)
        (Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm
        (fun x => if (order x.1).1 < v.1 then (1 : ℕ) else 0)
        (fun _ _ h => congrArg (fun w => if (order w).1 < v.1 then (1 : ℕ) else 0) h)
        (fun _ => by decide)
      convert hdiv using 1
      apply Finset.sum_congr rfl
      rintro ⟨w, k⟩ _
      change (if externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
          (Sum.inr (FiniteIndex.evenBlockReindex 2 S order
            ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, k)))) <
        externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
          (Sum.inl (externalInsertionInteractionLeg (E := E) v l)) then 1 else 0) =
        (if (order w).1 < v.1 then 1 else 0)
      exact if_congr
        (externalInsertionSlotLegSplitting_fixedRight_lt_leftInteraction_iff (E := E) T v l w k)
        rfl rfl


end Common
end SecondQuantization
