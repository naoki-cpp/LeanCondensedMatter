import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints

set_option linter.style.header false

/-!
# Normalized pairs under a binary position splitting

The normalized endpoint equivalence applies to arbitrary position splittings, including those that
reverse a transported pair. When the transported endpoints are increasing, normalization preserves
their order. Crossing parity is treated separately in `PerfectPairing.SplitCrossing`.
-/

namespace Combinatorics

variable {α β γ : Type*}
  [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype γ] [LinearOrder γ]

/-- Endpoint equivalence for the two local pair families of a binary splitting. -/
private noncomputable def PairingOn.splitPairEndpointEquiv
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    (P.NormalizedPair ⊕ Q.NormalizedPair) × Fin 2 ≃ γ :=
  ((Equiv.sumProdDistrib P.NormalizedPair Q.NormalizedPair (Fin 2)).trans
    (Equiv.sumCongr P.pairEndpointEquiv Q.pairEndpointEquiv)).trans e

omit [Fintype γ] [LinearOrder γ] in
/-- Partner compatibility of the transported endpoints for a binary pairing split. -/
private theorem PairingOn.ofSplit_pairEndpointEquiv_partner
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (pr : P.NormalizedPair ⊕ Q.NormalizedPair) :
    (PairingOn.ofSplit e P Q).partner
        (PairingOn.splitPairEndpointEquiv e P Q (pr, 0)) =
      PairingOn.splitPairEndpointEquiv e P Q (pr, 1) := by
  cases pr with
  | inl p =>
      exact P.partner_map_normalizedPair (PairingOn.ofSplit e P Q)
        (fun i => e (Sum.inl i)) (PairingOn.ofSplit_partner_inl e P Q) p
  | inr p =>
      exact Q.partner_map_normalizedPair (PairingOn.ofSplit e P Q)
        (fun i => e (Sum.inr i)) (PairingOn.ofSplit_partner_inr e P Q) p

/-- Normalized pairs of a pairing assembled from two independent parts are precisely
the normalized pairs of those parts, tagged by their side.

The position splitting is not required to preserve the ambient order: normalization may
reverse an individual transported pair. This equivalence is the reindexing input for
factorizing products of pair contractions over an arbitrary slot shuffle. -/
noncomputable def PairingOn.ofSplitNormalizedPairEquiv
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    P.NormalizedPair ⊕ Q.NormalizedPair ≃ (PairingOn.ofSplit e P Q).NormalizedPair :=
  (PairingOn.ofSplit e P Q).normalizedPairEquivOfEndpointEquiv
    (PairingOn.splitPairEndpointEquiv e P Q)
    (PairingOn.ofSplit_pairEndpointEquiv_partner e P Q)

/-- A pair from either half of a binary splitting keeps its original endpoint order
whenever the two transported endpoints are already increasing.

Unlike an arbitrary position splitting, this hypothesis rules out an orientation reversal for
the selected pair. In particular, a nonsymmetric fermionic contraction kernel can then be
evaluated on the transported endpoints in their original order. -/
theorem PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (pr : P.NormalizedPair ⊕ Q.NormalizedPair)
    (horder : match pr with
      | Sum.inl p => e (Sum.inl p.1.1) < e (Sum.inl p.1.2)
      | Sum.inr p => e (Sum.inr p.1.1) < e (Sum.inr p.1.2)) :
    (PairingOn.ofSplitNormalizedPairEquiv e P Q pr).1 =
      match pr with
      | Sum.inl p => (e (Sum.inl p.1.1), e (Sum.inl p.1.2))
      | Sum.inr p => (e (Sum.inr p.1.1), e (Sum.inr p.1.2)) := by
  cases pr <;>
    exact (PairingOn.ofSplit e P Q).normalizedPairEquivOfEndpointEquiv_pair_eq_of_lt
      (PairingOn.splitPairEndpointEquiv e P Q)
      (PairingOn.ofSplit_pairEndpointEquiv_partner e P Q) _ horder

end Combinatorics
