import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.FirstPair
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.DeletedPositions

set_option linter.style.header false

/-!
# Crossing-count deletion and first-pair recursion

This file isolates the purely combinatorial half of Wick/Bloch–de Dominicis recursion. It depends
only on a commutative semiring, an involutive scalar, a first-pair recurrence, and an admissibility
predicate stable under deletion. The crossing-count deletion formula and its parity law
supply the weight of the removed pair.
-/

namespace Combinatorics

open FiniteIndex

/-- The crossing count splits along the pair containing position `0`. -/
theorem Pairing.crossingCount_eraseZeroPair {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.crossingCount =
      pairing.eraseZeroPair.crossingCount + pairing.crossingsWithFirstPair := by
  classical
  set F := pairing.firstPair with hF
  set S := pairing.pairs with hS
  set A := S.erase F with hA
  have hFmem : F ∈ S := pairing.firstPair_mem_pairs
  have hFnotA : F ∉ A := fun h => (Finset.mem_erase.mp h).1 rfl
  have hsplit : S = insert F A := (Finset.insert_erase hFmem).symm
  have hcount {α : Type} [LinearOrder α] (B C : Finset (α × α)) :
      ((B.product C).filter fun pq => OrientedCrosses pq.1 pq.2).card =
        ∑ p ∈ B, (C.filter fun q => OrientedCrosses p q).card := by
    rw [Finset.card_filter]
    change (∑ i ∈ B ×ˢ C, if OrientedCrosses i.1 i.2 then 1 else 0) =
      ∑ p ∈ B, (C.filter fun q => OrientedCrosses p q).card
    rw [Finset.sum_product]
    simp_rw [Finset.card_filter]
  have hsum : pairing.crossingCount =
      (S.filter (fun q => OrientedCrosses F q)).card + ∑ p ∈ A, (S.filter (fun q => OrientedCrosses p q)).card := by
    rw [PairingOn.crossingCount, ← hS, hcount S S, hsplit,
      Finset.sum_insert hFnotA, ← hsplit]
  have hFterm : (S.filter (fun q => OrientedCrosses F q)).card = pairing.crossingsWithFirstPair := rfl
  have hAterm : ∀ p ∈ A, S.filter (fun q => OrientedCrosses p q) = A.filter (fun q => OrientedCrosses p q) := by
    intro p _
    have hnot : ¬ OrientedCrosses p pairing.firstPair := by
      rintro ⟨h1, -, -⟩
      exact absurd h1 (by simp [Pairing.firstPair])
    rw [hsplit, Finset.filter_insert, ite_eq_right hnot]
  have hsum' : pairing.crossingCount =
      pairing.crossingsWithFirstPair + ∑ p ∈ A, (A.filter (fun q => OrientedCrosses p q)).card := by
    rw [hsum, hFterm]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by rw [hAterm p hp]
  have hAcross : ((A.product A).filter (fun pp => OrientedCrosses pp.1 pp.2)).card =
      ∑ p ∈ A, (A.filter (fun q => OrientedCrosses p q)).card :=
    hcount A A
  have hbij :
      ((pairing.eraseZeroPair.pairs.product pairing.eraseZeroPair.pairs).filter
        (fun pp => OrientedCrosses pp.1 pp.2)).card =
      ((A.product A).filter (fun pp => OrientedCrosses pp.1 pp.2)).card := by
    let mapPair := pairing.eraseZeroPairEmbedding
    have hAimage : A = pairing.eraseZeroPair.pairs.image mapPair :=
      pairing.pairs_erase_firstPair_eq_image
    have hmap : A = pairing.eraseZeroPair.pairs.map mapPair := by
      rw [Finset.map_eq_image]
      exact hAimage
    rw [hcount pairing.eraseZeroPair.pairs pairing.eraseZeroPair.pairs, hcount A A]
    simp_rw [Finset.card_filter, hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun P _ => ?_
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if OrientedCrosses P Q then (1 : ℕ) else 0) =
      (if OrientedCrosses (mapPair P) (mapPair Q) then 1 else 0)
    exact if_congr (orientedCrosses_map_iff
      (fun i => (pairing.eraseZeroOrderIso i : Fin (2 * (n + 1))))
      pairing.eraseZeroOrderIso.strictMono P.1 P.2 Q.1 Q.2).symm rfl rfl
  rw [hsum', ← hAcross, PairingOn.crossingCount, hbij]
  omega

/-- The number of positions strictly between `0` and its partner. -/
def Pairing.interveningPositionCount {n : ℕ} (pairing : Pairing (n + 1)) : ℕ :=
  (pairing.partner 0).val - 1

/-- `crossingsWithFirstPair` and `interveningPositionCount` agree modulo two. -/
theorem Pairing.crossingsWithFirstPair_mod_two {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.crossingsWithFirstPair % 2 = pairing.interveningPositionCount % 2 := by
  classical
  set j : Fin (2 * (n + 1)) := pairing.partner 0 with hj
  set I : Finset (Fin (2 * (n + 1))) := Finset.Ioo 0 j with hI
  set C : Finset (Fin (2 * (n + 1))) := I.filter (fun k => j < pairing.partner k) with hC
  set D : Finset (Fin (2 * (n + 1))) := I.filter (fun k => pairing.partner k < j) with hD
  have hpartner_ne0 : ∀ k ∈ I, pairing.partner k ≠ 0 := by
    intro k hk h
    have hkj : k = j := by
      have h' := congrArg pairing.partner h
      rwa [pairing.partner_partner, ← hj] at h'
    have hklt : k < j := (Finset.mem_Ioo.mp hk).2
    rw [hkj] at hklt
    exact lt_irrefl _ hklt
  have hpartner_nej : ∀ k ∈ I, pairing.partner k ≠ j := by
    intro k hk h
    have hk0 : (0 : Fin (2 * (n + 1))) < k := (Finset.mem_Ioo.mp hk).1
    have hk0' : k = 0 := by
      have heq : pairing.partner k = pairing.partner 0 := by rw [h, hj]
      exact pairing.partner.injective heq
    rw [hk0'] at hk0
    exact lt_irrefl _ hk0
  have hsplitI : I = D ∪ C := by
    ext k
    simp only [hD, hC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy (pairing.partner k) j with h | h | h
      · exact Or.inl ⟨hk, h⟩
      · exact absurd h (hpartner_nej k hk)
      · exact Or.inr ⟨hk, h⟩
    · rintro (⟨hk, -⟩ | ⟨hk, -⟩) <;> exact hk
  have hdisjDC : Disjoint D C := by
    rw [Finset.disjoint_left]
    intro k hkD hkC
    exact absurd (Finset.mem_filter.mp hkD).2 (not_lt.mpr (Finset.mem_filter.mp hkC).2.le)
  have hCcard : C.card = pairing.crossingsWithFirstPair := by
    rw [Pairing.crossingsWithFirstPair]
    apply Finset.card_bij' (fun k _ => (k, pairing.partner k)) (fun pq _ => pq.1)
    · intro k hk
      simp only [hC, Finset.mem_filter, hI, Finset.mem_Ioo] at hk
      obtain ⟨⟨hk0, hkj⟩, hkgt⟩ := hk
      simp only [Finset.mem_filter]
      refine ⟨(pairing.mem_pairs_iff k (pairing.partner k)).2 ⟨?_, rfl⟩, ?_, ?_, ?_⟩
      · exact hkj.trans hkgt
      · exact hk0
      · exact hkj
      · exact hkgt
    · intro pq hpq
      simp only [Finset.mem_filter] at hpq
      obtain ⟨hpqmem, h1, h2, h3⟩ := hpq
      simp only [hC, Finset.mem_filter, hI, Finset.mem_Ioo]
      have hpartner : pairing.partner pq.1 = pq.2 := ((pairing.mem_pairs_iff pq.1 pq.2).1 hpqmem).2
      exact ⟨⟨h1, h2⟩, by rw [hpartner]; exact h3⟩
    · intro k _
      rfl
    · intro pq hpq
      simp only [Finset.mem_filter] at hpq
      obtain ⟨hpqmem, -, -, -⟩ := hpq
      have hpartner : pairing.partner pq.1 = pq.2 := ((pairing.mem_pairs_iff pq.1 pq.2).1 hpqmem).2
      exact Prod.ext rfl hpartner
  have hD_even : Even D.card := by
    apply pairing.even_card_of_partner_mem
    intro k hk
    have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
    have hpos : (0 : Fin (2 * (n + 1))) < pairing.partner k :=
      lt_of_le_of_ne (Fin.zero_le _) (Ne.symm (hpartner_ne0 k hkI))
    simp only [hD, hI, Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
    obtain ⟨⟨_, hkj⟩, hpj⟩ := hk
    exact ⟨⟨hpos, hpj⟩, by rw [pairing.partner_partner]; exact hkj⟩
  have hIcard : I.card = D.card + C.card := by
    rw [hsplitI, Finset.card_union_of_disjoint hdisjDC]
  have hIcard' : I.card = pairing.interveningPositionCount := by
    rw [hI, Fin.card_Ioo, Pairing.interveningPositionCount, hj]
    simp
  obtain ⟨k, hk⟩ := hD_even
  rw [← hIcard', hIcard, hCcard, hk]
  omega

/-- A scalar squaring to one weights the first-pair deletion by the number of intervening
positions. The identity needs only a multiplicative monoid. -/
theorem Pairing.pow_crossingCount_eraseZeroPair {R : Type*} [Monoid R] {n : ℕ}
    (pairing : Pairing (n + 1)) (ζ : R) (hζ : ζ * ζ = 1) :
    ζ ^ pairing.crossingCount =
      ζ ^ pairing.interveningPositionCount * ζ ^ pairing.eraseZeroPair.crossingCount := by
  rw [pairing.crossingCount_eraseZeroPair,
    Nat.add_comm pairing.eraseZeroPair.crossingCount, pow_add,
    pow_eq_pow_of_modEq (n := 2) pairing.crossingsWithFirstPair_mod_two
      (by simpa only [pow_two] using hζ)]

/-- The abstract first-pair recursion. -/
theorem moment_eq_pairing_sum_of_first_pair_recursion {α R : Type*} [CommSemiring R] (ζ : R)
    (hζ : ζ * ζ = 1) (moment : (n : ℕ) → (Fin (2 * n) → α) → R) (pairValue : α → α → R)
    (Admissible : (n : ℕ) → (Fin (2 * n) → α) → Prop)
    (moment_zero : ∀ C : Fin 0 → α, moment 0 C = 1)
    (admissible_erase : ∀ (n : ℕ) (C : Fin (2 * (n + 1)) → α), Admissible (n + 1) C →
      ∀ j : Fin (2 * n + 1),
        Admissible n (fun i : Fin (2 * n) => C ((j.succAbove i).succ)))
    (moment_succ : ∀ (n : ℕ) (C : Fin (2 * (n + 1)) → α), Admissible (n + 1) C →
      moment (n + 1) C =
        ∑ j : Fin (2 * n + 1), ζ ^ (j : ℕ) * pairValue (C 0) (C j.succ) *
          moment n (fun i : Fin (2 * n) => C ((j.succAbove i).succ))) :
    ∀ (n : ℕ) (C : Fin (2 * n) → α), Admissible n C →
      moment n C =
        ∑ P : Pairing n, ζ ^ P.crossingCount * ∏ pr ∈ P.pairs, pairValue (C pr.1) (C pr.2) := by
  intro n
  induction n with
  | zero =>
    intro C _
    have p0 : Pairing 0 :=
      PairingOn.ofPartner (Equiv.refl (Fin 0)) ⟨fun i => i.elim0, fun i => i.elim0⟩
    have hUniq : ∀ pairing : Pairing 0, pairing = p0 := fun pairing =>
      PairingOn.ext (Equiv.ext fun i => i.elim0)
    have hpairs0 : p0.pairs = (∅ : Finset (Fin 0 × Fin 0)) := by simp [PairingOn.pairs]
    have hcc0 : p0.crossingCount = 0 := by simp [PairingOn.crossingCount, hpairs0]
    rw [moment_zero, Fintype.sum_eq_single p0 (fun pairing hne => absurd (hUniq pairing) hne)]
    simp [hpairs0, hcc0]
  | succ m ih =>
    intro C hAdm
    rw [moment_succ m C hAdm]
    rw [Pairing.sum_eq_sum_sum_insertFirstPair
      (fun pairing : Pairing (m + 1) => ζ ^ pairing.crossingCount *
        ∏ pr ∈ pairing.pairs, pairValue (C pr.1) (C pr.2))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hIH := ih (fun i : Fin (2 * m) => C ((j.succAbove i).succ)) (admissible_erase m C hAdm j)
    rw [hIH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    set P := Q.insertFirstPair j.succ (Fin.succ_ne_zero j) with hP
    have hPe : P.eraseZeroPair = Q :=
      Q.eraseZeroPair_insertFirstPair j.succ (Fin.succ_ne_zero j)
    have hP0 : P.partner 0 = j.succ :=
      Q.insertFirstPair_partner_zero j.succ (Fin.succ_ne_zero j)
    have hweight : ζ ^ P.crossingCount = ζ ^ (j : ℕ) * ζ ^ Q.crossingCount := by
      rw [P.pow_crossingCount_eraseZeroPair ζ hζ, hPe,
        Pairing.interveningPositionCount, hP0]
      rfl
    have hpred : (P.partner 0).pred (P.partner_ne 0) = j := by
      apply Fin.succ_injective
      rw [Fin.succ_pred, hP0]
    have heraseiso : ∀ pr : Fin (2 * m), (P.eraseZeroOrderIso pr : Fin (2 * (m + 1))) =
        (j.succAbove pr).succ := by
      intro pr
      rw [Pairing.eraseZeroOrderIso, deletedPositionsOrderIso_apply, hpred]
    have hprod : ∏ pr ∈ P.pairs, pairValue (C pr.1) (C pr.2) =
        pairValue (C 0) (C j.succ) *
          ∏ pr ∈ Q.pairs, pairValue (C (j.succAbove pr.1).succ) (C (j.succAbove pr.2).succ) := by
      rw [P.prod_pairs_eq_firstPair_mul]
      congr 1
      rw [hPe]
      refine Finset.prod_congr rfl fun pr _ => ?_
      rw [heraseiso pr.1, heraseiso pr.2]
    rw [hweight, hprod]
    ring

end Combinatorics
