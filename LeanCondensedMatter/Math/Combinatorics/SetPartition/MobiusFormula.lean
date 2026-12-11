import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Mobius
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Stirling
import LeanCondensedMatter.Math.Combinatorics.StirlingPolynomial

set_option linter.style.header false

/-!
# Explicit Möbius formula for finite set partitions

The bottom-to-top Möbius coefficient of a nonempty partition lattice is
`(-1)^(n - 1) * (n - 1)!`. Grouping coarsenings by block count and taking the linear coefficient
of the Stirling polynomial identity gives the defining Möbius inversion relation directly.
Restriction factorization gives the formula for every interval.
-/

open scoped BigOperators
open IncidenceAlgebra

variable {α : Type*} [DecidableEq α]

namespace Finpartition

/-- For a nonempty finite set, the Möbius coefficient from the discrete partition to the
indiscrete partition is `(-1)^(n - 1) (n - 1)!`. -/
theorem mu_bot_top_eq_factorial {S : Finset α} (hS : S ≠ ∅) :
    mu ℤ (⊥ : Finpartition S) ⊤ =
      (-1 : ℤ) ^ (S.card - 1) * (S.card - 1).factorial := by
  classical
  let f : Finpartition S → ℤ := fun π => (descPochhammer ℤ π.parts.card).coeff 1
  have htop : (⊤ : Finpartition S) = Finpartition.indiscrete hS := by
    apply le_antisymm _ le_top
    intro B hB
    exact ⟨S, by simp [Finpartition.indiscrete], (⊤ : Finpartition S).le hB⟩
  have hsum (π : Finpartition S) :
      (if π = ⊤ then 1 else 0 : ℤ) = ∑ σ ∈ Finset.Ici π, f σ := by
    let e := (coarseningsOrderIsoBlockPartitions π).toEquiv
    rw [Finset.sum_subtype (Finset.Ici π)
      (fun σ => (Finset.mem_Ici : σ ∈ Finset.Ici π ↔ π ≤ σ)) f,
      ← Equiv.sum_comp e.symm (fun σ : {σ : Finpartition S // π ≤ σ} => f σ.1)]
    have he (Q : Finpartition π.parts) : (e.symm Q).1.parts.card = Q.parts.card := by
      have hc := card_parts_coarseningsOrderIsoBlockPartitions π (e.symm Q)
      change (e (e.symm Q)).parts.card = (e.symm Q).1.parts.card at hc
      rw [e.apply_symm_apply] at hc
      exact hc.symm
    change _ = ∑ Q : Finpartition π.parts, (descPochhammer ℤ (e.symm Q).1.parts.card).coeff 1
    simp_rw [he]
    rw [sum_partsCard_eq_stirlingSecond π.parts (fun k => (descPochhammer ℤ k).coeff 1)]
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1)
      (Combinatorics.X_pow_eq_sum_stirlingSecond_descPochhammer (F := ℤ) π.parts.card)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hc
    rw [← hc, Polynomial.coeff_X_pow]
    by_cases h : π = ⊤
    · subst π
      simp [htop, Finpartition.indiscrete]
    · have hn : π.parts.card ≠ 1 := by
        intro hn
        apply h
        rw [htop]
        apply Finpartition.ext
        simpa using (π.parts_card_eq_one_iff_parts_eq_singleton.mp hn)
      simp [h, Ne.symm hn]
  have hmain : f (⊥ : Finpartition S) = mu ℤ (⊥ : Finpartition S) ⊤ := by
    simpa [mul_ite] using
      (moebius_inversion_top f (fun π => if π = ⊤ then 1 else 0) hsum (⊥ : Finpartition S))
  rw [← hmain]
  change (descPochhammer ℤ (⊥ : Finpartition S).parts.card).coeff 1 = _
  rw [card_bot]
  have hcard : S.card = S.card - 1 + 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    omega
  conv_lhs => rw [hcard]
  exact Combinatorics.descPochhammer_coeff_one_succ (S.card - 1)

/-- Total bottom-to-top formula, including the empty partition lattice. -/
theorem mu_bot_top_eq_factorial_ite (S : Finset α) :
    mu ℤ (⊥ : Finpartition S) ⊤ =
      if S = ∅ then 1 else (-1 : ℤ) ^ (S.card - 1) * (S.card - 1).factorial := by
  by_cases hS : S = ∅
  · subst S
    have hbotTop : (⊥ : Finpartition (⊥ : Finset α)) = ⊤ := Subsingleton.elim _ _
    simp [hbotTop]
  · rw [ite_eq_right hS, mu_bot_top_eq_factorial hS]

/-- The Möbius coefficient from a partition to the top is determined by its number of blocks. -/
theorem mu_to_top_eq_factorial {S : Finset α} (π : Finpartition S) (hS : S ≠ ∅) :
    mu ℤ π ⊤ =
      (-1 : ℤ) ^ (π.parts.card - 1) * (π.parts.card - 1).factorial := by
  rw [mu_to_top_eq_mu_bot_top_parts]
  exact mu_bot_top_eq_factorial (π.parts_nonempty hS).ne_empty

/-- Explicit product formula for every interval in a finite set-partition lattice. -/
theorem mu_eq_prod_factorial {S : Finset α} {π σ : Finpartition S} (hπσ : π ≤ σ) :
    mu ℤ π σ =
      ∏ B : σ.parts,
        (-1 : ℤ) ^ ((π.restrict (σ.le B.2)).parts.card - 1) *
          ((π.restrict (σ.le B.2)).parts.card - 1).factorial := by
  rw [mu_eq_prod_restrict (R := ℤ) hπσ]
  apply Fintype.prod_congr
  intro B
  exact mu_to_top_eq_factorial (π.restrict (σ.le B.2)) (σ.ne_bot B.2)

end Finpartition
