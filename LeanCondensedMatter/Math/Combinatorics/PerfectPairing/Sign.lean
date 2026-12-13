import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity

set_option linter.style.header false

/-!
# Permutation signs of pair presentations

A permutation of `Fin (2 * n)` presents a perfect pairing when its two-element blocks list
every normalized pair, possibly with reversed endpoints. Its sign is the product of the
within-block reversal parity and the pairing crossing parity. With all endpoints in increasing
order, this is the usual Pfaffian matching sign `(-1)^cross(M)` (Eisenkölbl, Ishikawa and
Zeng, https://arxiv.org/abs/1311.6691); reversing an endpoint pair contributes an extra minus sign.

The geometric parity calculation works on any finite linear order. The permutation-sign statement
uses the explicit consecutive two-slot block coordinates of `Fin (2 * n)` and does not choose a
canonical enumeration of the pairs.
-/

namespace Combinatorics

variable {n : ℕ}

/-- Local shorthand for the generic finite-index block equivalence with block width two. -/
private def pairSlotIndexEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 :=
  FiniteIndex.blockEquiv (by ring)

/-- The two ambient positions carried by the `k`-th two-element block, in slot order. -/
def blockPair (τ : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (τ ((FiniteIndex.blockEquiv (by ring : 2 * n = n * 2)).symm (k, 0)),
    τ ((FiniteIndex.blockEquiv (by ring : 2 * n = n * 2)).symm (k, 1)))

private theorem sign_eq_pow_blockInversions (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign τ =
      (-1) ^ (∑ k : Fin n, if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) *
        (-1) ^ (∑ k : Fin n, ∑ l ∈ Finset.Ioi k,
          pairEndpointInversionCount (blockPair τ k) (blockPair τ l)) := by
  classical
  let e := (Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans (pairSlotIndexEquiv n).symm
  let f := e.trans τ
  have horder (k l : Fin n) (h : l < k) (s t : Fin 2) :
      ¬ e ⟨k, s⟩ < e ⟨l, t⟩ := by
    change ¬ (pairSlotIndexEquiv n).symm (k, s) < (pairSlotIndexEquiv n).symm (l, t)
    exact fun hlt => (lt_asymm h)
      ((FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne
        (by ring : 2 * n = n * 2) k l s t (ne_of_gt h)).1 hlt)
  have hrel : e.symm.trans f = τ := by
    rw [show f = e.trans τ from rfl, ← Equiv.trans_assoc, Equiv.symm_trans_self,
      Equiv.refl_trans]
  have hsign := sign_relative_eq_pow_orderedFamilyInversions e f horder
  rw [hrel] at hsign
  have hdiag (k : Fin n) : relativeBlockInversionCount e f k k =
      (if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) := by
    have hlt (s t : Fin 2) : (e ⟨k, s⟩ < e ⟨k, t⟩) ↔ s < t := by
      change (pairSlotIndexEquiv n).symm (k, s) < (pairSlotIndexEquiv n).symm (k, t) ↔ s < t
      exact FiniteIndex.blockEquiv_symm_lt_symm_iff_snd_lt_of_fst_eq
        (by ring : 2 * n = n * 2) (k, s) (k, t) rfl
    simp only [relativeBlockInversionCount, hlt, Fin.sum_univ_two,
      show ¬ (0 : Fin 2) < 0 by decide, show (0 : Fin 2) < 1 by decide,
      show ¬ (1 : Fin 2) < 0 by decide, show ¬ (1 : Fin 2) < 1 by decide,
      ite_false, ite_true, zero_add, add_zero]
    rfl
  have hcross (k l : Fin n) (h : k < l) :
      relativeBlockInversionCount e f k l =
        pairEndpointInversionCount (blockPair τ k) (blockPair τ l) := by
    have hpos (s t : Fin 2) : e ⟨k, s⟩ < e ⟨l, t⟩ :=
      (FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne
        (by ring : 2 * n = n * 2) k l s t h.ne).2 h
    simp only [relativeBlockInversionCount, hpos, ite_true,
      pairEndpointInversionCount, Fin.sum_univ_two,
      pairEndpointAt_zero, pairEndpointAt_one, blockPair]
    rfl
  rw [hsign]
  simp_rw [hdiag]
  rw [show (∑ k : Fin n, ∑ l ∈ Finset.Ioi k, relativeBlockInversionCount e f k l) =
      ∑ k : Fin n, ∑ l ∈ Finset.Ioi k,
        pairEndpointInversionCount (blockPair τ k) (blockPair τ l) from
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl =>
      hcross k l (Finset.mem_Ioi.1 hl)]

/-- A permutation that lists partners in consecutive two-element blocks has the Pfaffian
matching sign times one minus sign per reversed block. The permutation already enumerates all
endpoints, so no separate enumeration of the normalized pairs is required. -/
theorem Pairing.sign_eq_of_partner_blockPair (pairing : Pairing n)
    (τ : Equiv.Perm (Fin (2 * n)))
    (h : ∀ k : Fin n, pairing.partner (blockPair τ k).1 = (blockPair τ k).2) :
    Equiv.Perm.sign τ =
      (-1) ^ (∑ k : Fin n, if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) *
        (-1) ^ pairing.crossingCount := by
  rw [sign_eq_pow_blockInversions τ]
  congr 1
  refine pow_eq_pow_of_modEq (n := 2) (x := (-1 : ℤˣ)) ?_ (by decide)
  let E := (pairSlotIndexEquiv n).symm.trans τ
  refine pairing.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount
    (pairing.normalizedPairEquivOfEndpointEquiv E h) (blockPair τ) fun k => ?_
  rcases pairing.normalizedPairEquivOfEndpointEquiv_pair_eq_or_swap E h k with hk | hk
  · exact Or.inl hk.symm
  · exact Or.inr (congrArg Prod.swap hk.symm)

end Combinatorics
