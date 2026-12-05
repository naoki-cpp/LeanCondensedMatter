import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.SplitNormalizedPairs
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity

set_option linter.style.header false

/-!
# Crossing parity under a binary position splitting

For an order-preserving binary splitting, the global crossing parity differs from the sum
of the local crossing parities by the inter-sector position-inversion parity.
-/

namespace Combinatorics

variable {α β γ : Type*}
  [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype γ] [LinearOrder γ]

/-- The crossing parity of an assembled pairing is the sum of the local crossing parities
and the parity of the inter-sector position inversions. -/
theorem PairingOn.ofSplit_crossingCount_mod_two_eq_local_add_positionInversions
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (hleft : StrictMono (fun i : α => e (Sum.inl i)))
    (hright : StrictMono (fun i : β => e (Sum.inr i))) :
    (PairingOn.ofSplit e P Q).crossingCount % 2 =
      (P.crossingCount + Q.crossingCount +
        (∑ i : α, ∑ j : β, if e (Sum.inr j) < e (Sum.inl i) then 1 else 0)) % 2 := by
  classical
  let emb := PairingOn.ofSplitNormalizedPairEquiv e P Q
  have hpar :=
    (PairingOn.ofSplit e P Q).sum_geometricCrossings_mod_two_eq_positionInversions
      (fun p => emb (Sum.inl p)) (fun q => emb (Sum.inr q))
      (fun p q h => by cases emb.injective h)
      P.pairEndpointEquiv Q.pairEndpointEquiv
      (fun i => e (Sum.inl i)) (fun j => e (Sum.inr j))
      (fun p => Or.inl (by
        simpa only [PairingOn.pairEndpointEquiv_apply, pairEndpointAt_zero, pairEndpointAt_one] using
          (PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e P Q (Sum.inl p)
            (hleft (P.pairs_normalized p.2)))))
      (fun q => Or.inl (by
        simpa only [PairingOn.pairEndpointEquiv_apply, pairEndpointAt_zero, pairEndpointAt_one] using
          (PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e P Q (Sum.inr q)
            (hright (Q.pairs_normalized q.2)))))
  rw [← sum_sum_crosses_oriented_add
    (fun p : P.NormalizedPair => (emb (Sum.inl p)).1)
    (fun q : Q.NormalizedPair => (emb (Sum.inr q)).1)] at hpar
  rw [(PairingOn.ofSplit e P Q).crossingCount_eq_sum_sum_crosses_of_equiv emb,
    Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [P.sum_sum_crosses_map_eq_crossingCount
      (fun i => e (Sum.inl i)) hleft
      (fun p => (emb (Sum.inl p)).1) (Equiv.refl _)
      (fun p => PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e P Q (Sum.inl p)
        (hleft (P.pairs_normalized p.2))),
    Q.sum_sum_crosses_map_eq_crossingCount
      (fun i => e (Sum.inr i)) hright
      (fun p => (emb (Sum.inr p)).1) (Equiv.refl _)
      (fun p => PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e P Q (Sum.inr p)
        (hright (Q.pairs_normalized p.2)))]
  omega

end Combinatorics
