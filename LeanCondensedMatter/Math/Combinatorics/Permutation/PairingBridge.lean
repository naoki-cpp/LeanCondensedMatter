import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.Permutation.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Sign
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false

/-!
# Exchange-weighted pairing to permutation reduction

This module reduces the crossing-weighted sum from `PerfectPairing.Crossing` to the generic
permutation backend. The permutation sum itself is owned by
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

* `exchangeMatrix ζ` — the side-oriented pair-value matrix;
* `sideSplittingWeight ζ` — the global factor fixed by the chosen side splitting;
* `pairingSum_eq_permutationSum_of_inl_vanishing` — the one pairing-to-permutation reduction.

All pairing construction, listing, sign transport, selection-rule, and orientation-count machinery
is private implementation detail.
-/

namespace Combinatorics

variable {m n : ℕ}

/-- Interpret an integer unit `±1` as the corresponding parity exchange weight `1` or `ζ`.
This is private because sign transport is only an implementation device for the pairing bridge. -/
private noncomputable def exchangeUnitWeight {R : Type*} [CommSemiring R] (ζ : R) (u : ℤˣ) : R :=
  if u = 1 then 1 else ζ

/-! ## Private pairing ↔ permutation implementation -/

private def sideAssignment (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (σ : Equiv.Perm (Fin m)) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) σ).trans e

private def sidePairing (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (σ : Equiv.Perm (Fin m)) : Pairing m :=
  (PairingOn.sumSwap (Fin m)).transport (sideAssignment e σ).symm

private theorem sidePairing_partner_inl (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : (sidePairing e σ).val (e (Sum.inl i)) = e (Sum.inr (σ i)) := by
  simp [sidePairing, sideAssignment, PairingOn.transport_partner, PairingOn.sumSwap]

private theorem sidePairing_injective (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    Function.Injective (sidePairing e) := by
  intro σ τ h
  refine Equiv.ext fun i => Sum.inr.inj (e.injective ?_)
  rw [← sidePairing_partner_inl, ← sidePairing_partner_inl, h]

/-- The range consists exactly of bipartite pairings: the matching on the left
side determines the partners on the right by involutivity. -/
private theorem sidePairing_mem_range_of_isBipartite (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    {P : Pairing m} (h : P.IsBipartite e) : P ∈ Set.range (sidePairing e) := by
  let σ := P.sideMatching e h
  have hp (i : Fin m) : (sidePairing e σ).val (e (Sum.inl i)) =
      P.val (e (Sum.inl i)) :=
    (sidePairing_partner_inl e σ i).trans (P.partner_sideMatching e h i).symm
  refine ⟨σ, Subtype.ext (Equiv.ext fun x => ?_)⟩
  obtain ⟨i | j, rfl⟩ := e.surjective x
  · exact hp i
  · obtain ⟨i, rfl⟩ := σ.surjective j
    rw [← sidePairing_partner_inl e σ i, PairingOn.partner_partner, hp i, P.partner_partner]

private def blockSideEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
  ((Equiv.prodComm (Fin m) (Fin 2)).trans
    (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin m)))).trans (Equiv.boolProdEquivSum (Fin m))

/-! ## Private side-listing sign machinery -/

private def sideListingPerm (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (2 * m)) :=
  ((FiniteIndex.blockEquiv (Nat.mul_comm 2 m)).trans (blockSideEquiv m)).trans (sideAssignment e σ)

private noncomputable def sideReversedCount (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ k : Fin m, if e (Sum.inr (σ k)) < e (Sum.inl k) then 1 else 0

private theorem neg_one_pow_crossingCount_eq_of_sidePairing (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (σ : Equiv.Perm (Fin m)) :
    (-1 : ℤˣ) ^ (sidePairing e σ).crossingCount =
      Equiv.Perm.sign (sideListingPerm e (Equiv.refl _)) * (-1) ^ sideReversedCount e σ * Equiv.Perm.sign σ := by
  have hsign : Equiv.Perm.sign (sideListingPerm e σ) =
      (-1 : ℤˣ) ^ sideReversedCount e σ * (-1) ^ (sidePairing e σ).crossingCount := by
    have hblock (k : Fin m) :
        blockPair (sideListingPerm e σ) k = (e (Sum.inl k), e (Sum.inr (σ k))) := by
      simp [blockPair, sideListingPerm, sideAssignment, blockSideEquiv, finTwoEquiv]
    simpa only [hblock, sideReversedCount] using
      (sidePairing e σ).sign_eq_of_partner_blockPair (sideListingPerm e σ)
        (fun k => by rw [hblock, sidePairing_partner_inl])
  rw [sideListingPerm, sideAssignment, Equiv.Perm.sign_trans_trans] at hsign
  rw [← mul_left_cancel_iff (a := (-1 : ℤˣ) ^ sideReversedCount e σ), ← hsign]
  simp only [sideListingPerm, sideAssignment, Equiv.Perm.sign_trans_trans,
    Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul, mul_comm, mul_left_comm]
  rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- The splitting-dependent scalar factor in the exchange-sum reduction. Its internal construction
is deliberately hidden; callers only need that it depends on `ζ` and the chosen side splitting. -/
noncomputable def sideSplittingWeight {R : Type*} [CommSemiring R]
    (ζ : R) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) : R :=
  exchangeUnitWeight ζ (Equiv.Perm.sign (sideListingPerm e (Equiv.refl _)))

private theorem pairingWeight_sidePairing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (σ : Equiv.Perm (Fin m)) :
    ζ ^ (sidePairing e σ).crossingCount =
      sideSplittingWeight ζ e * ζ ^ sideReversedCount e σ *
        ζ ^ (Fintype.card (Fin m) - (orbitFinpartition σ).parts.card) := by
  have _ho : (orbitFinpartition σ).parts.card ≤ Fintype.card (Fin m) := by
    simpa only [Finset.card_univ] using (orbitFinpartition σ).card_parts_le_card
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
    (pow_eq_pow_of_modEq (n := 2) (cycleType_mod_two_eq_card_sub_card_orbitFinpartition σ)
      (by simpa only [pow_two] using hζ))

/-! ## Private selection rule and orientation absorption -/

private theorem exists_mem_pairs_inl_inl_of_not_isBipartite
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) {P : Pairing m}
    (h : ¬ P.IsBipartite e) :
    ∃ i i' : Fin m, (e (Sum.inl i), e (Sum.inl i')) ∈ P.pairs := by
  classical
  simp only [Pairing.IsBipartite, not_forall, not_exists] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨y, hy⟩ := e.surjective (P.val (e (Sum.inl i)))
  cases y with
  | inr j => exact absurd hy.symm (hi j)
  | inl i' =>
      have hpartner : P.val (e (Sum.inl i)) = e (Sum.inl i') := hy.symm
      rcases lt_or_gt_of_ne (show e (Sum.inl i) ≠ e (Sum.inl i') from
        fun h => P.property.2 _ (hpartner.trans h.symm)) with hlt | hgt
      · exact ⟨i, i', (P.mem_pairs_iff _ _).2 ⟨hlt, hpartner⟩⟩
      · exact ⟨i', i, (P.mem_pairs_iff _ _).2 ⟨hgt, by rw [← hpartner, P.partner_partner]⟩⟩

/-- The side-oriented pair-value matrix for exchange scalar `ζ`. -/
noncomputable def exchangeMatrix {R : Type*} [CommSemiring R]
    (ζ : R) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (pv : Fin (2 * m) → Fin (2 * m) → R) :
    Matrix (Fin m) (Fin m) R :=
  fun i j =>
    if e (Sum.inl i) < e (Sum.inr j) then
      pv (e (Sum.inl i)) (e (Sum.inr j))
    else
      ζ * pv (e (Sum.inr j)) (e (Sum.inl i))

/-- Each reversed block contributes one factor of `ζ` to the oriented kernel.
Use the actual normalized pair; no symmetry of `pv` is needed. -/
private theorem pow_sideReversedCount_mul_prod_pairs {R : Type*} [CommSemiring R]
    (ζ : R) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) (pv : Fin (2 * m) → Fin (2 * m) → R)
    (σ : Equiv.Perm (Fin m)) :
    ζ ^ sideReversedCount e σ *
        ∏ pr ∈ (sidePairing e σ).pairs, pv pr.1 pr.2 =
      ∏ i : Fin m, exchangeMatrix ζ e pv i (σ i) := by
  let E := (blockSideEquiv m).trans (sideAssignment e σ)
  have hpartner (i : Fin m) : (sidePairing e σ).val (E (i, 0)) = E (i, 1) := by
    simp [E, sideAssignment, blockSideEquiv, finTwoEquiv, sidePairing_partner_inl]
  let pairs := (sidePairing e σ).normalizedPairEquivOfEndpointEquiv E hpartner
  rw [(sidePairing e σ).prod_pairs_eq_prod_of_equiv pairs pv
    (fun i => pv (pairs i).1.1 (pairs i).1.2) (fun _ => rfl),
    sideReversedCount, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [pairs, (sidePairing e σ).normalizedPairEquivOfEndpointEquiv_apply E hpartner i]
  rcases lt_or_gt_of_ne (show e (Sum.inl i) ≠ e (Sum.inr (σ i)) from
    fun h => by simpa using e.injective h) with h | h <;>
    simp [exchangeMatrix, E, sideAssignment, blockSideEquiv, finTwoEquiv, h, asymm h]

/-- **Generic exchange-statistics reduction.** Only increasing pairs of left-side
positions need vanish: diagonal and reversed entries are never sampled. The side splitting
fixes a global factor, while the matrix absorbs local reversals. The involutive weight
identifies crossing parity with permutation cycle parity. -/
theorem pairingSum_eq_permutationSum_of_inl_vanishing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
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
  refine Fintype.sum_of_injective (sidePairing e) (sidePairing_injective e) _ _ ?_ ?_
  · intro P hP
    obtain ⟨i, j, hij⟩ := exists_mem_pairs_inl_inl_of_not_isBipartite e
      (fun h => hP (sidePairing_mem_range_of_isBipartite e h))
    rw [Finset.prod_eq_zero hij (hpv i j (P.pairs_normalized hij)), mul_zero]
  intro σ
  rw [pairingWeight_sidePairing ζ hζ e σ, ← pow_sideReversedCount_mul_prod_pairs ζ e pv σ]
  ring

end Combinatorics
