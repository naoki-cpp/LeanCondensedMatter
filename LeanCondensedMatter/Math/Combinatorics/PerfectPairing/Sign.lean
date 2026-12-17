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

/-- The two ambient positions carried by the `k`-th two-element block, in slot order. -/
def blockPair (τ : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (τ ((FiniteIndex.blockEquiv (Nat.mul_comm 2 n)).symm (k, 0)),
    τ ((FiniteIndex.blockEquiv (Nat.mul_comm 2 n)).symm (k, 1)))

/-- A permutation that lists partners in consecutive two-element blocks has the Pfaffian
matching sign times one minus sign per reversed block. The permutation already enumerates all
endpoints, so no separate enumeration of the normalized pairs is required. -/
theorem Pairing.sign_eq_of_partner_blockPair (pairing : Pairing n)
    (τ : Equiv.Perm (Fin (2 * n)))
    (h : ∀ k : Fin n, pairing.partner (blockPair τ k).1 = (blockPair τ k).2) :
    Equiv.Perm.sign τ =
      (-1) ^ (∑ k : Fin n, if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) *
        (-1) ^ pairing.crossingCount := by
  let slots := (FiniteIndex.blockEquiv (Nat.mul_comm 2 n)).symm
  let e := (Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans slots
  have hbefore (i j : Fin n) (hij : i < j) (s t : Fin 2) : e ⟨i, s⟩ < e ⟨j, t⟩ :=
    (FiniteIndex.blockEquiv_symm_lt_symm_iff_fst_lt_of_ne
      (Nat.mul_comm 2 n) i j s t hij.ne).2 hij
  have hsign := sign_relative_eq_pow_orderedFamilyInversions e (e.trans τ)
    (fun i j hji s t => (hbefore j i hji t s).not_gt)
  rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] at hsign
  rw [hsign]
  congr 1
  · -- Only the comparison of slots 0 and 1 contributes within each block.
    refine congrArg ((-1 : ℤˣ) ^ ·) (Finset.sum_congr rfl fun k _ => ?_)
    have hlt (s t : Fin 2) : e ⟨k, s⟩ < e ⟨k, t⟩ ↔ s < t :=
      FiniteIndex.blockEquiv_symm_lt_symm_iff_snd_lt_of_fst_eq
        (Nat.mul_comm 2 n) (k, s) (k, t) rfl
    simp [relativeBlockInversionCount, Fin.sum_univ_two, hlt]
    rfl
  · -- Between distinct blocks all four comparisons contribute, in either orientation.
    refine pow_eq_pow_of_modEq (n := 2) (x := (-1 : ℤˣ)) ?_ (by decide)
    unfold Nat.ModEq
    trans (∑ k : Fin n, ∑ l ∈ Finset.Ioi k,
      pairEndpointInversionCount (blockPair τ k) (blockPair τ l)) % 2
    · refine congrArg (· % 2) (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl => ?_)
      simp only [relativeBlockInversionCount, hbefore k l (Finset.mem_Ioi.mp hl), ite_true,
        pairEndpointInversionCount, Fin.sum_univ_two, pairEndpointAt_zero, pairEndpointAt_one]
      rfl
    refine pairing.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount
      (pairing.normalizedPairEquivOfEndpointEquiv (slots.trans τ) h) (blockPair τ) fun k => ?_
    rw [pairing.normalizedPairEquivOfEndpointEquiv_apply (slots.trans τ) h k]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

end Combinatorics
