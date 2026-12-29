import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Coarsening
import LeanCondensedMatter.Math.Combinatorics.IncidenceAlgebra.Mobius
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Stirling
import LeanCondensedMatter.Math.Combinatorics.StirlingPolynomial

set_option linter.style.header false

/-!
# Möbius coefficients on the partition lattice

The generic interval factors over the blocks of its coarser partition over any commutative
ring. On a nonempty support of size `k + 1`, the integer bottom-to-top coefficient is
`(-1)^k * k!` (Rota, *On the Foundations of Combinatorial Theory I*,
Example 1, Proposition 3, pp. 359–360). Grouping coarsenings by block count and taking the linear
coefficient of the Stirling polynomial identity gives the defining Möbius inversion relation directly.
Restriction factorization gives the formula for every interval.
-/

open scoped BigOperators
open IncidenceAlgebra

variable {α : Type*} [DecidableEq α]

namespace Finpartition

variable {a : Finset α}

/-- The partition-lattice Möbius function factors over the blocks of the coarser partition. -/
theorem mu_eq_prod_restrict {R : Type*} [CommRing R]
    {π σ : Finpartition a} (h : π ≤ σ) :
    mu R π σ = ∏ B : σ.parts, mu R (π.restrict (σ.le B.2))
      (⊤ : Finpartition (B : Finset α)) := by
  classical
  let x : {τ : Finpartition a // τ ≤ σ} := ⟨π, h⟩
  let y : {τ : Finpartition a // τ ≤ σ} := ⟨σ, le_rfl⟩
  rw [← mu_subtype_le_apply (R := R) x y,
    ← mu_orderIso_apply (R := R) (refinementsOrderIsoFiberPartitions σ) x y,
    mu_pi_apply]
  refine Finset.prod_congr rfl fun B _ => ?_
  change mu R (π.restrict (σ.le B.2)) (σ.restrict (σ.le B.2)) =
    mu R (π.restrict (σ.le B.2)) ⊤
  rw [restrict_self_part_eq_top σ B.2]

/-- The Möbius function from a partition to the top depends only on its block set. -/
theorem mu_to_top_eq_mu_bot_top_parts {R : Type*} [CommRing R] (π : Finpartition a) :
    mu R π ⊤ = mu R (⊥ : Finpartition π.parts) ⊤ := by
  classical
  let e := coarseningsOrderIsoBlockPartitions π
  let eIci : Set.Ici π ≃o Finpartition π.parts := e
  let x : {σ : Finpartition a // π ≤ σ} := ⟨π, le_rfl⟩
  let y : {σ : Finpartition a // π ≤ σ} := ⟨⊤, le_top⟩
  have hex : e x = (⊥ : Finpartition π.parts) := eIci.map_bot
  have hey : e y = (⊤ : Finpartition π.parts) := eIci.map_top
  have hiso := IncidenceAlgebra.mu_orderIso_apply (R := R) e x y
  have hambient := IncidenceAlgebra.mu_subtype_ge_apply (R := R) x y
  rw [hex, hey] at hiso
  exact (hiso.trans hambient).symm

/-- For a nonempty finite set, the Möbius coefficient from the discrete partition to the
indiscrete partition is `(-1)^k k!` for `k + 1` elements. -/
theorem mu_bot_top_eq_factorial {S : Finset α} {k : ℕ} (hk : S.card = k + 1) :
    mu ℤ (⊥ : Finpartition S) ⊤ = (-1 : ℤ) ^ k * k.factorial := by
  have hS : S ≠ ∅ := (Finset.card_pos.mp (by omega : 0 < S.card)).ne_empty
  classical
  let f : Finpartition S → ℤ := fun π => (descPochhammer ℤ π.parts.card).coeff 1
  have htop : (⊤ : Finpartition S).parts = {S} :=
    ((⊤ : Finpartition S).parts_nonempty hS).subset_singleton_iff.mp (parts_top_subset S)
  have hsum (π : Finpartition S) :
      (if π = ⊤ then 1 else 0 : ℤ) = ∑ σ ∈ Finset.Ici π, f σ := by
    let coeff := fun k => (descPochhammer ℤ k).coeff 1
    have hgroup := Fintype.sum_equiv (coarseningsOrderIsoBlockPartitions π).toEquiv
      (fun σ => f σ.1) (fun Q => coeff Q.parts.card)
      (fun σ => congrArg coeff (card_parts_coarseningsOrderIsoBlockPartitions π σ).symm)
    rw [Finset.sum_subtype (Finset.Ici π)
      (fun σ => (Finset.mem_Ici : σ ∈ Finset.Ici π ↔ π ≤ σ)) f,
      hgroup, sum_partsCard_eq_stirlingSecond π.parts coeff]
    unfold coeff
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1)
      (Combinatorics.X_pow_eq_sum_stirlingSecond_descPochhammer (F := ℤ) π.parts.card)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
    rw [← hc, Polynomial.coeff_X_pow]
    simp only [Finpartition.ext_iff, htop, ← π.parts_card_eq_one_iff_parts_eq_singleton]
    simp only [eq_comm]
  have hmain : f (⊥ : Finpartition S) = mu ℤ (⊥ : Finpartition S) ⊤ := by
    simpa [mul_ite] using
      (moebius_inversion_top f (fun π => if π = ⊤ then 1 else 0) hsum (⊥ : Finpartition S))
  rw [← hmain]
  change (descPochhammer ℤ (⊥ : Finpartition S).parts.card).coeff 1 = _
  rw [card_bot, hk]
  exact Combinatorics.descPochhammer_coeff_one_succ k

/-- Total bottom-to-top formula, including the empty partition lattice. -/
theorem mu_bot_top_eq_factorial_ite (S : Finset α) :
    mu ℤ (⊥ : Finpartition S) ⊤ =
      if S = ∅ then 1 else (-1 : ℤ) ^ (S.card - 1) * (S.card - 1).factorial := by
  by_cases hS : S = ∅
  · rw [ite_eq_left hS]
    subst S
    have hbotTop : (⊥ : Finpartition (⊥ : Finset α)) = ⊤ := Subsingleton.elim _ _
    simp [hbotTop]
  · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [ite_eq_right hS]
    exact mu_bot_top_eq_factorial (S := S) (k := S.card - 1) (by omega)

/-- The empty partition has diagonal value one. Otherwise the block count
determines the signed factorial. -/
theorem mu_to_top_eq_factorial {S : Finset α} (π : Finpartition S) :
    mu ℤ π ⊤ =
      if π.parts = ∅ then 1 else
        (-1 : ℤ) ^ (π.parts.card - 1) * (π.parts.card - 1).factorial := by
  rw [mu_to_top_eq_mu_bot_top_parts, mu_bot_top_eq_factorial_ite]

private theorem restrict_parts_card_pos {S : Finset α} (π σ : Finpartition S) (B : σ.parts) :
    1 ≤ (π.restrict (σ.le B.2)).parts.card :=
  Finset.one_le_card.mpr ((π.restrict (σ.le B.2)).parts_nonempty (σ.ne_bot B.2))

/-- Explicit product formula for every interval in a finite set-partition lattice. -/
theorem mu_eq_prod_factorial {S : Finset α} {π σ : Finpartition S} (hπσ : π ≤ σ) :
    mu ℤ π σ =
      ∏ B : σ.parts,
        (-1 : ℤ) ^ ((π.restrict (σ.le B.2)).parts.card - 1) *
          ((π.restrict (σ.le B.2)).parts.card - 1).factorial := by
  rw [mu_eq_prod_restrict (R := ℤ) hπσ]
  refine Fintype.prod_congr _ _ fun B => ?_
  have _hb := restrict_parts_card_pos π σ B
  rw [mu_to_top_eq_factorial, ite_eq_right
    ((π.restrict (σ.le B.2)).parts_nonempty (σ.ne_bot B.2)).ne_empty]

end Finpartition
