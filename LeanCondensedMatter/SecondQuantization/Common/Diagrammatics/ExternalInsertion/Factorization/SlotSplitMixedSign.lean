import LeanCondensedMatter.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Factorization.FixedSlotSplitOrder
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

/-- The ambient time-order sign cancels the inter-sector crossing sign, leaving
precisely the local external-support reordering sign. This is the sign identity
consumed by the pointwise reassembled pairing and Dyson amplitudes. -/
theorem externalInsertionMixedSplit_global_sign_mul_mixedInversionSign_eq_local
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : QuarticVertexOrder S := (S.orderIsoOfFin rfl).toEquiv
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    let localFixed := (externalInsertionStandardToMixedAtomicPositionEquiv externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let split :=
      ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
        (orderedLegToDiagramLeg S order)).trans
        (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    let mixedSplit :=
      (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))).trans split
    StrictAnti (σ ∘ f) →
    Equiv.Perm.sign
        (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ) *
      (-1 : ℤˣ) ^
        (∑ i : Fin (2 * (2 * T.card + E)),
          ∑ j : Fin (2 * (2 * S.card)),
            if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0) =
      Equiv.Perm.sign
        (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card))))) := by
  intro S order f localFixed split mixedSplit htime
  let localSign : ℤˣ :=
    Equiv.Perm.sign
      (Equiv.sumCongr localFixed (Equiv.refl (Fin (2 * (2 * S.card)))))
  let globalSign : ℤˣ :=
    Equiv.Perm.sign
      (externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ)
  let inversions : ℕ :=
    ∑ i : Fin (2 * (2 * T.card + E)),
      ∑ j : Fin (2 * (2 * S.card)),
        if mixedSplit (Sum.inr j) < mixedSplit (Sum.inl i) then 1 else 0
  let fixedSplit :
      (Fin (2 * (2 * T.card + E)) ⊕ Fin (2 * (2 * S.card))) ≃
        Fin (2 * (2 * n + E)) :=
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * (2 * T.card + E))))
      (orderedLegToDiagramLeg S order)).trans
      (externalInsertionSlotLegSplitting (E := E) (Finset.subset_univ T))).trans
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
  have hright0 :=
    externalInsertionSlotLegSplitting_right_strictMono_of_localOrder T externalTime σ
      (externalInsertionMixedTimeOrderedAtomicLegPosition_zero_strictMono_of_strictAnti
        (σ ∘ f) htime)
  have hmixedRight : StrictMono
      (fun j : Fin (2 * (2 * S.card)) => mixedSplit (Sum.inr j)) := by
    simpa only [mixedSplit, split, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply] using hright0
  have hcounts : Equiv.Perm.sign (fixedSplit.symm.trans mixedSplit) =
      (-1 : ℤˣ) ^ (fixedCount + inversions) :=
    sign_relative_binarySplittings_eq_inversionCounts
      fixedSplit mixedSplit hfixedLeft hfixedRight hmixedLeft hmixedRight
  let localPerm : Equiv.Perm
      (Fin (2 * (2 * T.card + E)) ⊕ Fin (2 * (2 * S.card))) :=
    Equiv.sumCongr localFixed (Equiv.refl _)
  let globalPerm : Equiv.Perm (Fin (2 * (2 * n + E))) :=
    externalInsertionStandardToMixedAtomicPositionEquiv externalTime σ
  have hcomposition :
      fixedSplit.symm.trans mixedSplit =
        ((fixedSplit.symm.trans localPerm).trans fixedSplit).trans globalPerm := by
    apply Equiv.ext
    intro p
    rfl
  have hrelative : Equiv.Perm.sign (fixedSplit.symm.trans mixedSplit) =
      localSign * globalSign := by
    rw [hcomposition, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm_trans_trans]
    exact mul_comm _ _
  have hsign : localSign * globalSign = (-1 : ℤˣ) ^ inversions := by
    rw [← hrelative, hcounts, pow_add,
      Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) fixedCount, hfixed]
    simp
  change globalSign * (-1 : ℤˣ) ^ inversions = localSign
  rw [← hsign, mul_left_comm globalSign localSign globalSign, Int.units_mul_self, mul_one]


end Common
end SecondQuantization
