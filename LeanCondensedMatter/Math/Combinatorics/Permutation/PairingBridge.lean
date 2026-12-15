import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.Permutation.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Sign
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false

/-!
# Exchange-weighted pairing to permutation reduction

This module owns the crossing-weighted perfect-pairing sum and the parity-sensitive bridge into the
generic permutation backend. The permutation sum itself is owned by
`Permutation.ConnectedDecomposition`, where arbitrary-`ζ` cycle weights factor over orbit blocks and
feed the generic cumulant machinery.

For `ζ = -1` in a commutative ring, the crossing sign is the usual Pfaffian matching sign;
for `ζ = 1`, the pairing sum is unsigned. The bipartite reduction is the combinatorial
content of the Pfaffian-to-determinant and matching-to-permanent identities, with the
ordering-dependent factor retained for an arbitrary side splitting. For grouped sides
the Pfaffian sign is `(-1)^(m(m-1)/2)` (Mizusaki, Oi & Shimizu, arXiv:1711.00369,
Eq. (A8)); interleaving the two sides in matching order instead gives unit sign.
Only the pairing-to-permutation bridge is parity-sensitive and assumes `ζ * ζ = 1`. Determinant and
permanent are deliberately not owned here; consumers that need those standard matrix invariants may
specialize the generic permutation sum locally.

The public surface owned here is intentionally small:

* `pairingSum ζ` — the crossing-weighted sum over perfect pairings;
* `exchangeMatrix ζ` — the side-oriented pair-value matrix;
* `sideSplittingWeight ζ` — the global factor fixed by the chosen side splitting;
* `pairingSum_eq_permutationSum_of_inl_vanishing` — the one pairing-to-permutation reduction.

All pairing construction, listing, sign transport, selection-rule, and orientation-count machinery
is private implementation detail.
-/

namespace Combinatorics

variable {m n : ℕ}

/-- The exchange-weighted sum over all perfect pairings. -/
noncomputable def pairingSum {R : Type*} [CommSemiring R] (ζ : R)
    (pv : Fin (2 * n) → Fin (2 * n) → R) : R :=
  ∑ P : Pairing n, P.evaluation (ζ ^ P.crossingCount) pv

/-- Interpret an integer unit `±1` as the corresponding parity exchange weight `1` or `ζ`.
This is private because sign transport is only an implementation device for the pairing bridge. -/
private noncomputable def exchangeUnitWeight {R : Type*} [CommSemiring R] (ζ : R) (u : ℤˣ) : R :=
  if u = 1 then 1 else ζ

/-! ## Private pairing ↔ permutation implementation -/

private def sidePairing (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) : Pairing m :=
  (PairingOn.sumSwap (Fin m)).transport
    ((Equiv.sumCongr (Equiv.refl (Fin m)) σ).trans e).symm

private theorem sidePairing_partner_inl (e : SideSplitting m) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : (sidePairing e σ).partner (e (Sum.inl i)) = e (Sum.inr (σ i)) := by
  simp [sidePairing, PairingOn.transport_partner, PairingOn.sumSwap, PairingOn.ofPartner]

/-- Bipartite pairings are exactly the permutations matching their two sides. -/
private noncomputable def sidePairingEquiv (e : SideSplitting m) :
    Equiv.Perm (Fin m) ≃ {P : Pairing m // P.IsBipartite e} where
  toFun σ := ⟨sidePairing e σ, fun i => ⟨σ i, sidePairing_partner_inl e σ i⟩⟩
  invFun P := P.1.sideMatching e P.2
  left_inv σ := by
    apply Equiv.ext
    intro i
    have hB : (sidePairing e σ).IsBipartite e :=
      fun j => ⟨σ j, sidePairing_partner_inl e σ j⟩
    change (sidePairing e σ).sideMatching e hB i = σ i
    apply Sum.inr.inj
    apply e.injective
    rw [← Pairing.partner_sideMatching e hB i, sidePairing_partner_inl]
  right_inv P := by
    apply Subtype.ext
    change sidePairing e (P.1.sideMatching e P.2) = P.1
    refine PairingOn.ext (Equiv.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    cases y with
    | inl i => rw [sidePairing_partner_inl, ← Pairing.partner_sideMatching e P.2 i]
    | inr j =>
        obtain ⟨i, rfl⟩ := (P.1.sideMatching e P.2).surjective j
        calc
          _ = e (Sum.inl i) := by
            rw [← sidePairing_partner_inl e (P.1.sideMatching e P.2) i,
              PairingOn.partner_partner]
          _ = _ := by rw [← Pairing.partner_sideMatching e P.2 i, P.1.partner_partner]

private def blockSideEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
  ((Equiv.prodComm (Fin m) (Fin 2)).trans
    (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin m)))).trans (Equiv.boolProdEquivSum (Fin m))

private noncomputable def sideEndpointEquiv (σ : Equiv.Perm (Fin m)) :
    Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
  (blockSideEquiv m).trans (Equiv.sumCongr (Equiv.refl (Fin m)) σ)

private theorem sidePairing_partner_sideEndpoint
    (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (sidePairing e σ).partner (e (sideEndpointEquiv σ (i, 0))) =
      e (sideEndpointEquiv σ (i, 1)) := by
  simp [sideEndpointEquiv, blockSideEquiv, finTwoEquiv, sidePairing_partner_inl]

private noncomputable def sidePairEquiv (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) :
    Fin m ≃ (sidePairing e σ).NormalizedPair :=
  (sidePairing e σ).normalizedPairEquivOfEndpointEquiv
    ((sideEndpointEquiv σ).trans e) (sidePairing_partner_sideEndpoint e σ)

private noncomputable def sidePair (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Fin (2 * m) × Fin (2 * m) :=
  (sidePairEquiv e σ i).1

/-- Normalize the two side endpoints once, independently of the exchange weight. -/
private theorem sidePair_eq (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    sidePair e σ i =
      if e (Sum.inl i) < e (Sum.inr (σ i)) then (e (Sum.inl i), e (Sum.inr (σ i)))
      else (e (Sum.inr (σ i)), e (Sum.inl i)) := by
  have hpair : sidePair e σ i = (e (Sum.inl i), e (Sum.inr (σ i))) ∨
      sidePair e σ i = (e (Sum.inr (σ i)), e (Sum.inl i)) := by
    unfold sidePair sidePairEquiv
    simpa [sideEndpointEquiv, blockSideEquiv, finTwoEquiv] using
      (sidePairing e σ).normalizedPairEquivOfEndpointEquiv_pair_eq_or_swap
        ((sideEndpointEquiv σ).trans e) (sidePairing_partner_sideEndpoint e σ) i
  have hn : (sidePair e σ i).1 < (sidePair e σ i).2 :=
    (sidePairing e σ).pairs_normalized (sidePairEquiv e σ i).2
  rcases hpair with h | h
  · rw [h] at hn
    rw [h, ite_eq_left hn]
  · rw [h] at hn
    rw [h, ite_eq_right (asymm hn)]

/-! ## Private side-listing sign machinery -/

private noncomputable def sideListingEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (FiniteIndex.blockEquiv (by ring : 2 * m = m * 2)).trans (blockSideEquiv m)

private noncomputable def sideListingPerm (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (2 * m)) :=
  (sideListingEquiv m).trans ((Equiv.sumCongr (Equiv.refl (Fin m)) σ).trans e)

private noncomputable def baseListingPerm (e : SideSplitting m) : Equiv.Perm (Fin (2 * m)) :=
  (sideListingEquiv m).trans e

private noncomputable def sideReversedCount (e : SideSplitting m)
    (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ k : Fin m, if e (Sum.inr (σ k)) < e (Sum.inl k) then 1 else 0

private theorem neg_one_pow_crossingCount_eq_of_sidePairing (e : SideSplitting m)
    (σ : Equiv.Perm (Fin m)) :
    (-1 : ℤˣ) ^ (sidePairing e σ).crossingCount =
      Equiv.Perm.sign (baseListingPerm e) * (-1) ^ sideReversedCount e σ * Equiv.Perm.sign σ := by
  have hsign : Equiv.Perm.sign (sideListingPerm e σ) =
      (-1 : ℤˣ) ^ sideReversedCount e σ * (-1) ^ (sidePairing e σ).crossingCount := by
    have hblock (k : Fin m) :
        blockPair (sideListingPerm e σ) k = (e (Sum.inl k), e (Sum.inr (σ k))) := by
      simp [blockPair, sideListingPerm, sideListingEquiv, blockSideEquiv, finTwoEquiv]
    simpa only [hblock, sideReversedCount] using
      (sidePairing e σ).sign_eq_of_partner_blockPair (sideListingPerm e σ)
        (fun k => by rw [hblock, sidePairing_partner_inl])
  rw [sideListingPerm, Equiv.Perm.sign_trans_trans] at hsign
  rw [← mul_left_cancel_iff (a := (-1 : ℤˣ) ^ sideReversedCount e σ), ← hsign]
  simp only [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul, baseListingPerm, mul_comm, mul_left_comm]
  rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- The splitting-dependent scalar factor in the exchange-sum reduction. Its internal construction
is deliberately hidden; callers only need that it depends on `ζ` and the chosen side splitting. -/
noncomputable def sideSplittingWeight {R : Type*} [CommSemiring R]
    (ζ : R) (e : SideSplitting m) : R :=
  exchangeUnitWeight ζ (Equiv.Perm.sign (baseListingPerm e))

private theorem pairingWeight_sidePairing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) :
    ζ ^ (sidePairing e σ).crossingCount =
      sideSplittingWeight ζ e * ζ ^ sideReversedCount e σ * ζ ^ (transpositionGenerators (Fin m)).wordLength σ := by
  let weight : ℤˣ →* R := {
    toFun := exchangeUnitWeight ζ
    map_one' := by simp [exchangeUnitWeight]
    map_mul' := by
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp [exchangeUnitWeight, hζ] }
  have hneg : weight (-1) = ζ := by simp [weight, exchangeUnitWeight]
  have hsign := congrArg weight (neg_one_pow_crossingCount_eq_of_sidePairing e σ)
  rw [Equiv.Perm.sign_of_cycleType σ, map_mul, map_mul, map_pow, map_pow, map_pow, hneg] at hsign
  refine hsign.trans ?_
  exact congrArg (sideSplittingWeight ζ e * ζ ^ sideReversedCount e σ * ·)
    (pow_eq_pow_of_modEq (n := 2) (transposition_wordLength_mod_two σ) (by simpa only [pow_two] using hζ))

/-! ## Private selection rule and orientation absorption -/

private theorem exists_mem_pairs_inl_inl_of_not_isBipartite (e : SideSplitting m) {P : Pairing m}
    (h : ¬ P.IsBipartite e) :
    ∃ i i' : Fin m, (e (Sum.inl i), e (Sum.inl i')) ∈ P.pairs := by
  classical
  simp only [Pairing.IsBipartite, not_forall, not_exists] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨y, hy⟩ := e.surjective (P.partner (e (Sum.inl i)))
  cases y with
  | inr j => exact absurd hy.symm (hi j)
  | inl i' =>
      have hpartner : P.partner (e (Sum.inl i)) = e (Sum.inl i') := hy.symm
      rcases lt_or_gt_of_ne (show e (Sum.inl i) ≠ e (Sum.inl i') from
        fun h => P.partner_ne _ (hpartner.trans h.symm)) with hlt | hgt
      · exact ⟨i, i', (P.mem_pairs_iff _ _).2 ⟨hlt, hpartner⟩⟩
      · exact ⟨i', i, (P.mem_pairs_iff _ _).2 ⟨hgt, by rw [← hpartner, P.partner_partner]⟩⟩

/-- The side-oriented pair-value matrix for exchange scalar `ζ`. -/
noncomputable def exchangeMatrix {R : Type*} [CommSemiring R]
    (ζ : R) (e : SideSplitting m) (pv : Fin (2 * m) → Fin (2 * m) → R) :
    Matrix (Fin m) (Fin m) R :=
  fun i j =>
    if e (Sum.inl i) < e (Sum.inr j) then
      pv (e (Sum.inl i)) (e (Sum.inr j))
    else
      ζ * pv (e (Sum.inr j)) (e (Sum.inl i))

private theorem pow_sideReversedCount_mul_prod_sidePair {R : Type*} [CommSemiring R]
    (ζ : R) (e : SideSplitting m) (pv : Fin (2 * m) → Fin (2 * m) → R)
    (σ : Equiv.Perm (Fin m)) :
    ζ ^ sideReversedCount e σ *
        ∏ i : Fin m, pv (sidePair e σ i).1 (sidePair e σ i).2 =
      ∏ i : Fin m, exchangeMatrix ζ e pv i (σ i) := by
  classical
  simp only [sideReversedCount]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (show e (Sum.inl i) ≠ e (Sum.inr (σ i)) from
    fun h => by simpa using e.injective h) with h | h <;>
    simp [sidePair_eq, exchangeMatrix, h, asymm h]

/-- **Generic exchange-statistics reduction.** Only increasing pairs of left-side
positions need vanish: diagonal and reversed entries are never sampled. The side splitting
fixes a global factor, while the matrix absorbs local reversals. The involutive weight
identifies crossing parity with permutation cycle parity. -/
theorem pairingSum_eq_permutationSum_of_inl_vanishing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : SideSplitting m)
    (pv : Fin (2 * m) → Fin (2 * m) → R)
    (hpv : ∀ i j : Fin m, e (Sum.inl i) < e (Sum.inl j) →
      pv (e (Sum.inl i)) (e (Sum.inl j)) = 0) :
    pairingSum ζ pv =
      sideSplittingWeight ζ e *
        permutationSum ζ (exchangeMatrix ζ e pv) Finset.univ := by
  classical
  change pairingSum ζ pv =
    sideSplittingWeight ζ e *
      permutationSum ζ (fun i j => exchangeMatrix ζ e pv i j) Finset.univ
  rw [pairingSum, permutationSum_univ_eq_sum_perm, Finset.mul_sum]
  simp only [PairingOn.evaluation]
  symm
  refine Fintype.sum_of_injective (sidePairing e)
    (Subtype.val_injective.comp (sidePairingEquiv e).injective) _ _ ?_ ?_
  · intro P hP
    have h : ¬ P.IsBipartite e := by
      intro hb
      obtain ⟨σ, hσ⟩ := (sidePairingEquiv e).surjective ⟨P, hb⟩
      exact hP ⟨σ, congrArg Subtype.val hσ⟩
    obtain ⟨i, j, hij⟩ := exists_mem_pairs_inl_inl_of_not_isBipartite e h
    rw [Finset.prod_eq_zero hij (hpv i j (P.pairs_normalized hij)), mul_zero]
  intro σ
  rw [(sidePairing e σ).prod_pairs_eq_prod_of_equiv
    (sidePairEquiv e σ) pv (fun i => pv (sidePair e σ i).1 (sidePair e σ i).2)
    (fun _ => rfl)]
  rw [pairingWeight_sidePairing ζ hζ e σ]
  rw [← pow_sideReversedCount_mul_prod_sidePair ζ e pv σ]
  ring

end Combinatorics
