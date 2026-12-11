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
ordering-dependent factor retained for an arbitrary side splitting. See G. Rote,
*Determinants and Pfaffians: Algebraic and Combinatorial Approaches*.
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

private theorem exchangeUnitWeight_mul {R : Type*} [CommSemiring R] (ζ : R) (hζ : ζ * ζ = 1)
    (u v : ℤˣ) :
    exchangeUnitWeight ζ (u * v) = exchangeUnitWeight ζ u * exchangeUnitWeight ζ v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [exchangeUnitWeight, hζ]

private noncomputable def exchangeUnitWeightHom {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) : ℤˣ →* R where
  toFun := exchangeUnitWeight ζ
  map_one' := by simp [exchangeUnitWeight]
  map_mul' := exchangeUnitWeight_mul ζ hζ

private theorem exchangeUnitWeight_neg_one_pow {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (k : ℕ) :
    exchangeUnitWeight ζ ((-1 : ℤˣ) ^ k) = ζ ^ k := by
  change exchangeUnitWeightHom ζ hζ ((-1 : ℤˣ) ^ k) = ζ ^ k
  rw [map_pow]
  simp [exchangeUnitWeightHom, exchangeUnitWeight]

private theorem exchangeUnitWeight_sign_eq_cycleWeight {α R : Type*}
    [Fintype α] [DecidableEq α] [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (σ : Equiv.Perm α) :
    exchangeUnitWeight ζ (Equiv.Perm.sign σ) = ζ ^ (transpositionGenerators α).wordLength σ := by
  rw [Equiv.Perm.sign_of_cycleType, exchangeUnitWeight_neg_one_pow ζ hζ]
  exact pow_eq_pow_of_modEq (n := 2) (transposition_wordLength_mod_two σ) (by simpa only [pow_two] using hζ)

/-! ## Private pairing ↔ permutation implementation -/

private def sidePairing (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) : Pairing m :=
  (PairingOn.sumSwap (Fin m)).transport
    ((Equiv.sumCongr (Equiv.refl (Fin m)) σ).trans e).symm

private theorem sidePairing_partner_inl (e : SideSplitting m) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : (sidePairing e σ).partner (e (Sum.inl i)) = e (Sum.inr (σ i)) := by
  simp [sidePairing, PairingOn.transport_partner, PairingOn.sumSwap, PairingOn.ofPartner]

private theorem sidePairing_partner_inr (e : SideSplitting m) (σ : Equiv.Perm (Fin m))
    (j : Fin m) : (sidePairing e σ).partner (e (Sum.inr j)) = e (Sum.inl (σ.symm j)) := by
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
        rw [sidePairing_partner_inr]
        have hi := Pairing.partner_sideMatching e P.2 ((P.1.sideMatching e P.2).symm j)
        rw [Equiv.apply_symm_apply] at hi
        rw [← hi, P.1.partner_partner]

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

private theorem blockPair_sideListingPerm (e : SideSplitting m) (σ : Equiv.Perm (Fin m))
    (k : Fin m) :
    blockPair (sideListingPerm e σ) k = (e (Sum.inl k), e (Sum.inr (σ k))) := by
  rw [blockPair_apply]
  simp [sideListingPerm, sideListingEquiv, blockSideEquiv, finTwoEquiv]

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
    simpa only [blockPair_sideListingPerm, sideReversedCount] using
      (sidePairing e σ).sign_eq_of_presentsPairs (sideListingPerm e σ)
        ((sidePairing e σ).presentsPairs_of_partner_blockPair (sideListingPerm e σ)
          (fun k => by rw [blockPair_sideListingPerm, sidePairing_partner_inl]))
  have hlisting :
      Equiv.Perm.sign (sideListingPerm e σ) =
        Equiv.Perm.sign (baseListingPerm e) * Equiv.Perm.sign σ := by
    rw [sideListingPerm, baseListingPerm]
    simp [Equiv.Perm.sign_trans_trans, mul_comm]
  rw [hlisting] at hsign
  calc
    (-1 : ℤˣ) ^ (sidePairing e σ).crossingCount =
        (-1 : ℤˣ) ^ sideReversedCount e σ *
          ((-1 : ℤˣ) ^ sideReversedCount e σ *
            (-1 : ℤˣ) ^ (sidePairing e σ).crossingCount) := by
      rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = _ := by rw [← hsign]; ac_rfl

/-- The splitting-dependent scalar factor in the exchange-sum reduction. Its internal construction
is deliberately hidden; callers only need that it depends on `ζ` and the chosen side splitting. -/
noncomputable def sideSplittingWeight {R : Type*} [CommSemiring R]
    (ζ : R) (e : SideSplitting m) : R :=
  exchangeUnitWeight ζ (Equiv.Perm.sign (baseListingPerm e))

private theorem pairingWeight_sidePairing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : SideSplitting m) (σ : Equiv.Perm (Fin m)) :
    ζ ^ (sidePairing e σ).crossingCount =
      sideSplittingWeight ζ e * ζ ^ sideReversedCount e σ * ζ ^ (transpositionGenerators (Fin m)).wordLength σ := by
  simpa only [exchangeUnitWeight_mul ζ hζ, exchangeUnitWeight_neg_one_pow ζ hζ,
    exchangeUnitWeight_sign_eq_cycleWeight ζ hζ, sideSplittingWeight] using
    congrArg (exchangeUnitWeight ζ) (neg_one_pow_crossingCount_eq_of_sidePairing e σ)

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

private theorem sum_pairings_eq_sum_perm_of_inl_vanishing {R : Type*} [CommSemiring R]
    (e : SideSplitting m) (w : Pairing m → R)
    (pv : Fin (2 * m) → Fin (2 * m) → R)
    (hpv : ∀ i i' : Fin m, pv (e (Sum.inl i)) (e (Sum.inl i')) = 0) :
    (∑ P : Pairing m, w P * ∏ pr ∈ P.pairs, pv pr.1 pr.2) =
      ∑ σ : Equiv.Perm (Fin m),
        w (sidePairing e σ) * ∏ i : Fin m, pv (sidePair e σ i).1 (sidePair e σ i).2 := by
  classical
  have hzero : ∀ P ∈ (Finset.univ : Finset (Pairing m)),
      P ∉ Finset.univ.filter (fun P : Pairing m => P.IsBipartite e) →
        w P * ∏ pr ∈ P.pairs, pv pr.1 pr.2 = 0 := by
    intro P _ hP
    obtain ⟨i, j, hij⟩ := exists_mem_pairs_inl_inl_of_not_isBipartite e (P := P)
      (by simpa using hP)
    rw [Finset.prod_eq_zero hij (hpv i j), mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero,
    Finset.sum_subtype (p := fun P : Pairing m => P.IsBipartite e)
      (Finset.univ.filter fun P : Pairing m => P.IsBipartite e)
      (fun _ => by simp) (fun P => w P * ∏ pr ∈ P.pairs, pv pr.1 pr.2),
    ← Equiv.sum_comp (sidePairingEquiv e)
      (fun P : {P : Pairing m // P.IsBipartite e} =>
        w P.1 * ∏ pr ∈ P.1.pairs, pv pr.1 pr.2)]
  change (∑ σ : Equiv.Perm (Fin m),
    w (sidePairing e σ) * ∏ pr ∈ (sidePairing e σ).pairs, pv pr.1 pr.2) = _
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(sidePairing e σ).prod_pairs_eq_prod_of_equiv
    (sidePairEquiv e σ) pv (fun i => pv (sidePair e σ i).1 (sidePair e σ i).2)
    (fun _ => rfl)]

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

/-- **Generic exchange-statistics reduction.** If the pair value vanishes on two left-side
positions, the crossing-weighted pairing sum reduces to the cycle-weighted permutation sum of the
side-oriented matrix, up to the factor fixed by the side splitting. The involutive hypothesis is
needed only to identify crossing parity with permutation cycle parity. -/
theorem pairingSum_eq_permutationSum_of_inl_vanishing {R : Type*} [CommSemiring R]
    (ζ : R) (hζ : ζ * ζ = 1) (e : SideSplitting m)
    (pv : Fin (2 * m) → Fin (2 * m) → R)
    (hpv : ∀ i i' : Fin m, pv (e (Sum.inl i)) (e (Sum.inl i')) = 0) :
    pairingSum ζ pv =
      sideSplittingWeight ζ e *
        permutationSum ζ (exchangeMatrix ζ e pv) Finset.univ := by
  classical
  change pairingSum ζ pv =
    sideSplittingWeight ζ e *
      permutationSum ζ (fun i j => exchangeMatrix ζ e pv i j) Finset.univ
  rw [pairingSum]
  simp only [PairingOn.evaluation]
  rw [sum_pairings_eq_sum_perm_of_inl_vanishing e _ pv hpv,
    permutationSum_univ_eq_sum_perm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pairingWeight_sidePairing ζ hζ e σ]
  rw [← pow_sideReversedCount_mul_prod_sidePair ζ e pv σ]
  ring

end Combinatorics
