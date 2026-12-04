import LeanCondensedMatter.Math.Combinatorics.ExchangeSign
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.Order.PermutationSign
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity

set_option linter.style.header false

/-!
# Permutation signs of pair presentations

A permutation of `Fin (2 * n)` presents a perfect pairing when its two-element blocks list
every normalized pair, possibly with reversed endpoints. Its sign is the product of the
within-block reversal parity and the pairing crossing parity.

The geometric parity calculation works on any finite linear order. The permutation-sign statement
uses the explicit consecutive two-slot block coordinates of `Fin (2 * n)` and does not choose a
canonical enumeration of the pairs.
-/

namespace Combinatorics

variable {n : ℕ}

/-- Local shorthand for the generic finite-index block equivalence with block width two. -/
private def pairSlotIndexEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 :=
  FiniteIndex.blockEquiv (by ring)

private theorem pairSlotIndexEquiv_symm_lt_iff (n : ℕ) (x y : Fin n × Fin 2) :
    (pairSlotIndexEquiv n).symm x < (pairSlotIndexEquiv n).symm y ↔
      x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  simpa [pairSlotIndexEquiv] using
    (FiniteIndex.blockEquiv_lt_iff (by ring : 2 * n = n * 2)
      ((pairSlotIndexEquiv n).symm x) ((pairSlotIndexEquiv n).symm y))

private def blockPos (τ : Equiv.Perm (Fin (2 * n))) (x : Fin n × Fin 2) : Fin (2 * n) :=
  τ ((pairSlotIndexEquiv n).symm x)

/-- The two ambient positions carried by the `k`-th two-element block, in slot order. -/
def blockPair (τ : Equiv.Perm (Fin (2 * n))) (k : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (blockPos τ (k, 0), blockPos τ (k, 1))

/-- The two positions of a block, written through the block-slot presentation. `blockPos` is an
implementation detail, so this is how a caller outside this module computes a `blockPair`. -/
theorem blockPair_apply (τ : Equiv.Perm (Fin (2 * n))) (k : Fin n) :
    blockPair τ k =
      (τ ((FiniteIndex.blockEquiv (by ring : 2 * n = n * 2)).symm (k, 0)),
        τ ((FiniteIndex.blockEquiv (by ring : 2 * n = n * 2)).symm (k, 1))) :=
  rfl

private noncomputable def blockInversionCount (τ : Equiv.Perm (Fin (2 * n)))
    (k l : Fin n) : ℕ :=
  ∑ s : Fin 2, ∑ t : Fin 2,
    if (pairSlotIndexEquiv n).symm (k, s) < (pairSlotIndexEquiv n).symm (l, t) then
      if blockPos τ (l, t) < blockPos τ (k, s) then 1 else 0
    else 0

private theorem blockInversionCount_of_gt (τ : Equiv.Perm (Fin (2 * n)))
    {k l : Fin n} (h : l < k) : blockInversionCount τ k l = 0 := by
  unfold blockInversionCount
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  apply ite_eq_right
  rw [pairSlotIndexEquiv_symm_lt_iff]
  rintro (hlt | ⟨heq, -⟩)
  · exact absurd hlt (asymm h)
  · exact absurd heq (Ne.symm (ne_of_lt h))

private theorem blockInversionCount_self (τ : Equiv.Perm (Fin (2 * n))) (k : Fin n) :
    blockInversionCount τ k k =
      (if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) := by
  have hnotlt : ∀ s t : Fin 2, ¬ (s < t) →
      ¬ ((pairSlotIndexEquiv n).symm (k, s) < (pairSlotIndexEquiv n).symm (k, t)) := by
    intro s t hst hlt
    rcases (pairSlotIndexEquiv_symm_lt_iff n (k, s) (k, t)).1 hlt with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl k)
    · exact hst h
  have hlt01 : (pairSlotIndexEquiv n).symm (k, 0) < (pairSlotIndexEquiv n).symm (k, 1) :=
    (pairSlotIndexEquiv_symm_lt_iff n (k, 0) (k, 1)).2
      (Or.inr ⟨rfl, (by decide : (0 : Fin 2) < 1)⟩)
  simp only [blockInversionCount, Fin.sum_univ_two,
    ite_eq_right (hnotlt 0 0 (by decide)), ite_eq_left hlt01,
    ite_eq_right (hnotlt 1 0 (by decide)), ite_eq_right (hnotlt 1 1 (by decide)),
    zero_add, add_zero, blockPair]
  rfl

private theorem blockInversionCount_of_lt (τ : Equiv.Perm (Fin (2 * n)))
    {k l : Fin n} (h : k < l) :
    blockInversionCount τ k l = pairEndpointInversionCount (blockPair τ k) (blockPair τ l) := by
  have hpos (s t : Fin 2) :
      (pairSlotIndexEquiv n).symm (k, s) < (pairSlotIndexEquiv n).symm (l, t) :=
    (pairSlotIndexEquiv_symm_lt_iff n (k, s) (l, t)).2 (Or.inl h)
  simp only [blockInversionCount, Fin.sum_univ_two, hpos, ite_true,
    pairEndpointInversionCount, blockPair]
  ac_rfl

private theorem sign_eq_pow_blockInversions (τ : Equiv.Perm (Fin (2 * n))) :
    Equiv.Perm.sign τ =
      (-1) ^ (∑ k : Fin n, if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) *
        (-1) ^ (∑ k : Fin n, ∑ l ∈ Finset.Ioi k,
          pairEndpointInversionCount (blockPair τ k) (blockPair τ l)) := by
  classical
  have hsign : Equiv.Perm.sign τ =
      (-1 : ℤˣ) ^ (∑ k : Fin n, ∑ l : Fin n, blockInversionCount τ k l) :=
    sign_eq_neg_one_pow_sum_familyInversions
      ((Equiv.sigmaEquivProd (Fin n) (Fin 2)).trans (pairSlotIndexEquiv n).symm) τ
  have hsplit (k : Fin n) :
      (∑ l : Fin n, blockInversionCount τ k l) =
        blockInversionCount τ k k + ∑ l ∈ Finset.Ioi k, blockInversionCount τ k l := by
    have hIci : (∑ l ∈ Finset.Ici k, blockInversionCount τ k l) =
        ∑ l : Fin n, blockInversionCount τ k l := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro l _ hl
      exact blockInversionCount_of_gt τ (by simpa [Finset.mem_Ici, not_le] using hl)
    rw [← hIci, ← Finset.Ioi_insert, Finset.sum_insert (by simp)]
  have hcross : (∑ k : Fin n, ∑ l ∈ Finset.Ioi k, blockInversionCount τ k l) =
      ∑ k : Fin n, ∑ l ∈ Finset.Ioi k,
        pairEndpointInversionCount (blockPair τ k) (blockPair τ l) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl =>
      blockInversionCount_of_lt τ (Finset.mem_Ioi.1 hl)
  rw [hsign]
  simp_rw [hsplit, Finset.sum_add_distrib, blockInversionCount_self]
  rw [hcross, pow_add]

/-- A permutation of ambient positions **presents** a pairing when its two-element blocks are
exactly the normalized pairs of `pairing`, each in either endpoint order. -/
def Pairing.PresentsPairs (pairing : Pairing n) (τ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∃ e : Fin n ≃ pairing.NormalizedPair, ∀ k : Fin n,
    blockPair τ k = (e k).1 ∨ blockPair τ k = (e k).1.swap

/-- **Sign under presentation.** If a permutation's two-element blocks carry the normalized pairs of
`pairing`, each in either endpoint order, its sign is `-1` to the number of reversed blocks times
`-1` to `pairing`'s crossing count. -/
theorem Pairing.sign_eq_of_presentsPairs (pairing : Pairing n) (τ : Equiv.Perm (Fin (2 * n)))
    (h : pairing.PresentsPairs τ) :
    Equiv.Perm.sign τ =
      (-1) ^ (∑ k : Fin n, if (blockPair τ k).2 < (blockPair τ k).1 then 1 else 0) *
        (-1) ^ pairing.crossingCount := by
  classical
  obtain ⟨e, hpres⟩ := h
  rw [sign_eq_pow_blockInversions τ]
  congr 1
  refine pow_eq_of_mod_two_eq (ζ := (-1 : ℤˣ)) (by decide) ?_
  exact pairing.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount e (blockPair τ) hpres

/-- **Criterion for presenting a pairing.** A permutation presents a pairing as soon as each of its
two-element blocks carries a pair of partners. No enumeration has to be supplied: the blocks are
disjoint and there are as many of them as there are pairs, so they exhaust the pairs. -/
theorem Pairing.presentsPairs_of_partner_blockPair (pairing : Pairing n)
    (τ : Equiv.Perm (Fin (2 * n)))
    (h : ∀ k : Fin n, pairing.partner (blockPair τ k).1 = (blockPair τ k).2) :
    pairing.PresentsPairs τ := by
  classical
  have hpartner : ∀ k : Fin n,
      pairing.partner (τ ((pairSlotIndexEquiv n).symm (k, 0))) =
        τ ((pairSlotIndexEquiv n).symm (k, 1)) := h
  let e := pairing.normalizedPairEquivOfEndpointEquiv
    ((pairSlotIndexEquiv n).symm.trans τ) hpartner
  refine ⟨e, fun k => ?_⟩
  have horient : (e k).1 = blockPair τ k ∨ (e k).1 = (blockPair τ k).swap :=
    pairing.normalizedPairEquivOfEndpointEquiv_pair_eq_or_swap
      ((pairSlotIndexEquiv n).symm.trans τ) hpartner k
  rcases horient with hk | hk
  · exact Or.inl hk.symm
  · exact Or.inr (by rw [hk, Prod.swap_swap])

end Combinatorics
