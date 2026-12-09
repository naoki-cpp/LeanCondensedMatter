import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.DeletedPositions
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false

/-!
# First-pair decomposition

Erasing position zero and its partner and inserting a first pair are inverse operations.
The increasing coordinate map on remaining positions identifies the residual normalized pairs.
The resulting equivalence `Pairing.equivSigma` reindexes finite sums and products without
requiring crossing geometry.
-/

namespace Combinatorics

open FiniteIndex

/-- The two distinguished positions form a partner-closed left summand. -/
private theorem Pairing.isSplit_firstPair {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.IsSplit (deletedPositionsSumEquiv (2 * n)
      (pairing.partner 0) (pairing.partner_ne 0)) := by
  intro b
  cases b
  · exact ⟨true, rfl⟩
  · exact ⟨false, pairing.partner_partner 0⟩

/-- Remove position `0` and its partner, reindexing the remaining positions increasingly. -/
noncomputable def Pairing.eraseZeroPair {n : ℕ} (pairing : Pairing (n + 1)) : Pairing n :=
  pairing.splitRight (deletedPositionsSumEquiv (2 * n)
    (pairing.partner 0) (pairing.partner_ne 0)) pairing.isSplit_firstPair

/-- Increasing equivalence used by `eraseZeroPair`. -/
noncomputable def Pairing.eraseZeroOrderIso {n : ℕ} (pairing : Pairing (n + 1)) :
    Fin (2 * n) ≃o
      deletedPositions (2 * n) (pairing.partner 0) :=
  deletedPositionsOrderIso (2 * n) (pairing.partner 0) (pairing.partner_ne 0)

@[simp]
theorem Pairing.eraseZeroOrderIso_partner {n : ℕ} (pairing : Pairing (n + 1))
    (i : Fin (2 * n)) :
    ((pairing.eraseZeroOrderIso ((pairing.eraseZeroPair).partner i) :
      Fin (2 * (n + 1)))) =
    pairing.partner (pairing.eraseZeroOrderIso i) := by
  exact (PairingOn.partner_splitRight _ pairing.isSplit_firstPair i).symm

private theorem Pairing.eraseZeroPair_mem_pairs_iff {n : ℕ} (pairing : Pairing (n + 1))
    (i k : Fin (2 * n)) :
    (i, k) ∈ (pairing.eraseZeroPair).pairs ↔
      ((pairing.eraseZeroOrderIso i : Fin (2 * (n + 1))),
        (pairing.eraseZeroOrderIso k : Fin (2 * (n + 1)))) ∈ pairing.pairs := by
  let e : Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
    OrderEmbedding.ofStrictMono (fun i => pairing.eraseZeroOrderIso i)
      (fun _ _ h => pairing.eraseZeroOrderIso.strictMono h)
  exact (pairing.eraseZeroPair.mem_pairs_map_iff pairing e
    (fun i => (pairing.eraseZeroOrderIso_partner i).symm) i k).symm

/-- The first endpoint of a normalized pair other than `firstPair` is a remaining position. -/
private theorem Pairing.mem_pairs_firstEndpoint_mem_deletedPositions {n : ℕ}
    (pairing : Pairing (n + 1))
    {p : Fin (2 * (n + 1)) × Fin (2 * (n + 1))} (hp : p ∈ pairing.pairs)
    (hne : p ≠ pairing.firstPair) :
    p.1 ∈ deletedPositions (2 * n) (pairing.partner 0) := by
  have hne' : (⟨p, hp⟩ : pairing.NormalizedPair) ≠
      ⟨pairing.firstPair, pairing.firstPair_mem_pairs⟩ :=
    fun h => hne (congrArg Subtype.val h)
  have h := pairing.pairEndpoint_ne_of_normalizedPair_ne _ _ hne'
  have hEnds := And.intro (h 0 0) (h 0 1)
  simp only [pairEndpointAt_zero, pairEndpointAt_one] at hEnds
  change p.1 ≠ 0 ∧ p.1 ≠ pairing.partner 0 at hEnds
  simp [deletedPositions, hEnds.1, hEnds.2]

/-- Map a pair of remaining positions to its original ambient positions. -/
noncomputable def Pairing.eraseZeroPairEmbedding {n : ℕ} (pairing : Pairing (n + 1)) :
    (Fin (2 * n) × Fin (2 * n)) ↪
      (Fin (2 * (n + 1)) × Fin (2 * (n + 1))) :=
  let e := pairing.eraseZeroOrderIso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  e.prodMap e

/-- The ambient pairs other than the first pair are exactly the embedded smaller pairing's pairs. -/
theorem Pairing.pairs_erase_firstPair_eq_map {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.pairs.erase pairing.firstPair =
      pairing.eraseZeroPair.pairs.map pairing.eraseZeroPairEmbedding := by
  classical
  rw [Finset.map_eq_image]
  ext p
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, hp⟩
    have h1 := pairing.mem_pairs_firstEndpoint_mem_deletedPositions hp hne
    let e : Fin (2 * n) ↪o Fin (2 * (n + 1)) :=
      OrderEmbedding.ofStrictMono (fun i => pairing.eraseZeroOrderIso i)
        (fun _ _ h => pairing.eraseZeroOrderIso.strictMono h)
    have hfirst : ∃ i, e i = p.1 := by
      refine ⟨pairing.eraseZeroOrderIso.symm ⟨p.1, h1⟩, ?_⟩
      change (↑(pairing.eraseZeroOrderIso (pairing.eraseZeroOrderIso.symm ⟨p.1, h1⟩)) :
        Fin (2 * (n + 1))) = p.1
      simp
    obtain ⟨q, hq⟩ := pairing.eraseZeroPair.exists_normalizedPairEmbedding_eq_of_firstEndpoint
      pairing e (fun i => (pairing.eraseZeroOrderIso_partner i).symm) ⟨p, hp⟩ hfirst
    exact ⟨q.1, q.2, congrArg Subtype.val hq⟩
  · rintro ⟨pr, hpr, rfl⟩
    refine ⟨?_, (pairing.eraseZeroPair_mem_pairs_iff pr.1 pr.2).1 hpr⟩
    intro heq
    have h0 : (pairing.eraseZeroOrderIso pr.1 : Fin (2 * (n + 1))) ≠ 0 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (pairing.eraseZeroOrderIso pr.1).property).2).1
    exact h0 (congrArg Prod.fst heq)

/-- The pairing on a two-element type. -/
private def boolPairing : PairingOn Bool :=
  PairingOn.ofPartner (Equiv.swap false true) (by decide)

private theorem boolPairing_unique (P : PairingOn Bool) : P = boolPairing := by
  apply PairingOn.ext
  apply Equiv.ext
  intro b
  cases b
  · change P.partner false = true
    cases h : P.partner false
    · exact (P.partner_ne false h).elim
    · rfl
  · change P.partner true = false
    cases h : P.partner true
    · rfl
    · exact (P.partner_ne true h).elim

/-- Insert a new pair `(0, j)` ahead of a smaller pairing. -/
noncomputable def Pairing.insertFirstPair {n : ℕ} (pairing : Pairing n) (j : Fin (2 * (n + 1)))
    (hj : j ≠ (0 : Fin (2 * (n + 1)))) : Pairing (n + 1) :=
  PairingOn.ofSplit (deletedPositionsSumEquiv (2 * n) j hj) boolPairing pairing

@[simp]
theorem Pairing.insertFirstPair_partner_zero {n : ℕ} (pairing : Pairing n)
    (j : Fin (2 * (n + 1))) (hj : j ≠ (0 : Fin (2 * (n + 1)))) :
    (pairing.insertFirstPair j hj).partner 0 = j := by
  exact PairingOn.ofSplit_partner_inl (deletedPositionsSumEquiv (2 * n) j hj)
    boolPairing pairing false

/-- Inserting and then erasing the new first pair recovers the smaller pairing. -/
theorem Pairing.eraseZeroPair_insertFirstPair {n : ℕ} (pairing : Pairing n)
    (j : Fin (2 * (n + 1))) (hj : j ≠ (0 : Fin (2 * (n + 1)))) :
    (pairing.insertFirstPair j hj).eraseZeroPair = pairing := by
  simp only [Pairing.eraseZeroPair, Pairing.insertFirstPair_partner_zero]
  exact congrArg Prod.snd ((PairingOn.splitEquiv
    (deletedPositionsSumEquiv (2 * n) j hj)).apply_symm_apply (boolPairing, pairing))

/-- Erasing and reinserting the first pair recovers the original pairing. -/
theorem Pairing.insertFirstPair_eraseZeroPair {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.eraseZeroPair.insertFirstPair (pairing.partner 0)
      (pairing.partner_ne 0) = pairing := by
  let e := deletedPositionsSumEquiv (2 * n) (pairing.partner 0) (pairing.partner_ne 0)
  have h := pairing.isSplit_firstPair
  change PairingOn.ofSplit e boolPairing (pairing.splitRight e h) = pairing
  rw [← boolPairing_unique (pairing.splitLeft e h)]
  exact congrArg Subtype.val ((PairingOn.splitEquiv e).symm_apply_apply ⟨pairing, h⟩)

/-- A pairing decomposes into the partner of `0` and the smaller pairing obtained by erasing it. -/
noncomputable def Pairing.equivSigma (n : ℕ) :
    Pairing (n + 1) ≃ Σ _ : {j : Fin (2 * (n + 1)) // j ≠ (0 : Fin (2 * (n + 1)))}, Pairing n where
  toFun pairing := ⟨⟨pairing.partner 0, pairing.partner_ne 0⟩, pairing.eraseZeroPair⟩
  invFun jQ := jQ.2.insertFirstPair jQ.1.1 jQ.1.2
  left_inv pairing := pairing.insertFirstPair_eraseZeroPair
  right_inv jQ := by
    obtain ⟨⟨j, hj⟩, Q⟩ := jQ
    refine Sigma.ext (Subtype.ext ?_) ?_
    · exact Q.insertFirstPair_partner_zero j hj
    · exact heq_of_eq (Q.eraseZeroPair_insertFirstPair j hj)


/-- A product over `pairing.pairs` splits into the `firstPair` factor times a product over the
smaller pairing's own pairs. -/
theorem Pairing.prod_pairs_eq_firstPair_mul {n : ℕ} {M : Type*} [CommMonoid M]
    (pairing : Pairing (n + 1)) (f : Fin (2 * (n + 1)) × Fin (2 * (n + 1)) → M) :
    ∏ pr ∈ pairing.pairs, f pr =
      f pairing.firstPair *
        ∏ pr ∈ pairing.eraseZeroPair.pairs,
          f ((pairing.eraseZeroOrderIso pr.1 : Fin (2 * (n + 1))),
            (pairing.eraseZeroOrderIso pr.2 : Fin (2 * (n + 1)))) := by
  classical
  have hnot : pairing.firstPair ∉ pairing.eraseZeroPair.pairs.map
      pairing.eraseZeroPairEmbedding := by
    rw [← pairing.pairs_erase_firstPair_eq_map]
    simp
  change (∏ pr ∈ pairing.pairs, f pr) =
    f pairing.firstPair * ∏ pr ∈ pairing.eraseZeroPair.pairs, f (pairing.eraseZeroPairEmbedding pr)
  rw [← Finset.insert_erase pairing.firstPair_mem_pairs,
    pairing.pairs_erase_firstPair_eq_map, Finset.prod_insert hnot, Finset.prod_map]

/-- A sum over `Pairing (n + 1)`, reindexed as a double sum over a peeled position and the smaller
pairing. -/
theorem Pairing.sum_eq_sum_sum_insertFirstPair {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Pairing (n + 1) → M) :
    ∑ pairing : Pairing (n + 1), F pairing =
      ∑ j : Fin (2 * n + 1), ∑ Q : Pairing n,
        F (Q.insertFirstPair j.succ (Fin.succ_ne_zero j)) := by
  rw [← Equiv.sum_comp (Pairing.equivSigma n).symm F, Fintype.sum_sigma]
  let e :
      {j : Fin (2 * (n + 1)) // j ≠ 0} ≃ Fin (2 * n + 1) :=
    (finSuccAboveEquiv (0 : Fin (2 * n + 2))).symm
  refine Fintype.sum_equiv e
    (fun x => ∑ Q : Pairing n, F ((Pairing.equivSigma n).symm ⟨x, Q⟩))
    (fun j => ∑ Q : Pairing n, F (Q.insertFirstPair j.succ (Fin.succ_ne_zero j)))
    fun x => ?_
  apply Finset.sum_congr rfl
  intro Q _
  have hxSubtype :=
    (finSuccAboveEquiv (0 : Fin (2 * n + 2))).apply_symm_apply x
  have hx : (e x).succ = x.1 := by
    change ((finSuccAboveEquiv (0 : Fin (2 * n + 2))).symm x).succ = x.1
    have hxVal := congrArg Subtype.val hxSubtype
    rw [finSuccAboveEquiv_apply] at hxVal
    simpa using hxVal
  simp only [Pairing.equivSigma, Equiv.coe_fn_symm_mk, hx]

end Combinatorics
