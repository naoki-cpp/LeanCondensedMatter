import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SlotLegSplitting
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.SlotSplitMixedOrder

set_option linter.style.header false

/-!
# Permutation signs for external-support and vacuum slot splitting

The support is ordered in its own mixed-time coordinates. On explicitly ordered
vacuum chambers, the ambient permutation sign cancels the inter-sector inversion
sign, leaving the support permutation sign. These identities do not use labels,
thermal kernels, or a choice of particle statistics.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

/-- Each complementary vertex has four legs with identical comparison against
any one support leg, so the fixed inter-sector inversion count is even. -/
private theorem externalInsertionSlotLegSplitting_fixedInversionCount_mod_two_eq_zero
    {E N : ℕ} (T : Finset (Fin N)) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    (∑ i : Fin (2 * (2 * T.card + E)), ∑ j : Fin (2 * (2 * S.card)),
      if externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inr j) <
        externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T) (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  apply Nat.mod_eq_zero_of_dvd
  rw [← Equiv.sum_comp (externalInsertionLegEquiv E T).symm]
  refine Finset.dvd_sum fun leg _ => ?_
  rw [← Equiv.sum_comp (FiniteIndex.evenBlockEquiv 2 S.card).symm]
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    (Equiv.sigmaEquivProd (Fin S.card) (Fin 4)).symm _ ?_ (fun _ => by decide)
  rintro ⟨w, k⟩ ⟨w', k'⟩ h
  change w = w' at h
  subst w'
  let v : ↥(Finset.univ : Finset (Fin N)) := ⟨(order w).1, Finset.mem_univ _⟩
  let p := externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
    (Sum.inl ((externalInsertionLegEquiv E T).symm leg))
  have hr (q : Fin 4) :
      externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
        (Sum.inr ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, q))) =
          externalInsertionInteractionLeg (E := E) v q := by
    simpa only [S, order, v, Equiv.apply_symm_apply] using
      (externalInsertionSlotLegSplitting_orderedRight_apply (E := E) T
        ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, q)))
  change (if externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
      (Sum.inr ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, k))) < p then (1 : ℕ) else 0) =
    (if externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)
      (Sum.inr ((FiniteIndex.evenBlockEquiv 2 S.card).symm (w, k'))) < p then 1 else 0)
  rw [hr k, hr k']
  cases leg with
  | inl e =>
      have hlt (q : Fin 4) : ¬ externalInsertionInteractionLeg (E := E) v q < p := by
        dsimp only [p]
        rw [externalInsertionSlotLegSplitting_external]
        exact not_lt_of_ge (le_of_lt (externalInsertionExternalLeg_lt_interactionLeg e v q))
      rw [ite_eq_right (hlt k), ite_eq_right (hlt k')]
  | inr ul =>
      rcases ul with ⟨u, l⟩
      let u' : ↥(Finset.univ : Finset (Fin N)) := ⟨u.1, Finset.mem_univ _⟩
      have hp : p = externalInsertionInteractionLeg (E := E) u' l :=
        externalInsertionSlotLegSplitting_left_interaction (Finset.subset_univ T) u l
      have hne : v ≠ u' := by
        intro h
        exact (Finset.mem_sdiff.mp (order w).2).2 ((congrArg Subtype.val h).symm ▸ u.2)
      rw [hp]
      simp only [externalInsertionInteractionLeg_lt_iff, hne, false_and, or_false]

/-- The ambient time-order sign cancels the inter-sector crossing sign, leaving
precisely the local external-support reordering sign. This is the sign identity
consumed by the pointwise reassembled pairing and Dyson amplitudes. -/
theorem externalInsertionMixedSplit_global_sign_mul_mixedInversionSign_eq_local
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let mixedSplit := externalInsertionMixedSlotLegSplitting T externalTime σ
    StrictAnti (σ ∘ f) →
    Equiv.Perm.sign
        (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) *
      (-1 : ℤˣ) ^
        (∑ i : Fin (2 * (2 * T.card + E)),
          ∑ j : Fin (2 * (2 * S.card)),
            if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) =
      Equiv.Perm.sign localFixed := by
  intro S f localFixed mixedSplit htime
  let fixedSplit :
      (Fin (2 * (2 * T.card + E)) ⊕ Fin (2 * (2 * S.card))) ≃
        Fin (2 * (2 * n + E)) :=
    (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T)).trans
      (finCongr (by simp)).symm
  let fixedCount : ℕ :=
    ∑ i : Fin (2 * (2 * T.card + E)),
      ∑ j : Fin (2 * (2 * S.card)),
        if fixedSplit (Sum.inr j) < fixedSplit (Sum.inl i) then 1 else 0
  have hfixed : fixedCount % 2 = 0 :=
    externalInsertionSlotLegSplitting_fixedInversionCount_mod_two_eq_zero (E := E) T
  have hfixedLeft : StrictMono
      (fun i : Fin (2 * (2 * T.card + E)) => fixedSplit (Sum.inl i)) := by
    intro a b hab
    exact externalInsertionSlotLegSplitting_left_strictMono (E := E) T hab
  have hfixedRight : StrictMono
      (fun j : Fin (2 * (2 * S.card)) => fixedSplit (Sum.inr j)) := by
    intro a b hab
    exact externalInsertionSlotLegSplitting_orderedRight_strictMono (E := E) T hab
  have hmixedLeft : StrictMono
      (fun i : Fin (2 * (2 * T.card + E)) => mixedSplit (Sum.inl i)) :=
    externalInsertionLeftMixedPosition_split_strictMono T externalTime σ
  have hmixedRight : StrictMono
      (fun j : Fin (2 * (2 * S.card)) => mixedSplit (Sum.inr j)) :=
    externalInsertionSlotLegSplitting_right_strictMono_of_localOrder T externalTime σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
        (σ ∘ f) htime)
  let localPerm : Equiv.Perm
      (Fin (2 * (2 * T.card + E)) ⊕ Fin (2 * (2 * S.card))) :=
    Equiv.sumCongr localFixed (Equiv.refl _)
  let globalPerm : Equiv.Perm (Fin (2 * (2 * n + E))) :=
    externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ
  have hcomposition : mixedSplit = localPerm.trans (fixedSplit.trans globalPerm) := by
    apply Equiv.ext
    intro p
    rfl
  simpa only [localPerm, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one] using
    (sign_global_mul_binaryInversions_eq_local fixedSplit mixedSplit localPerm globalPerm
      hcomposition hfixedLeft hfixedRight hmixedLeft hmixedRight hfixed)


end Common
end SecondQuantization
