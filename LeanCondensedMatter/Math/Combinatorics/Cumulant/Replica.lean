import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Stirling
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanCondensedMatter.Math.Combinatorics.StirlingPolynomial
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Replica polynomials for finite-set connected expansions

A partition with `k` blocks admits an independent replica label on every block, producing the
factor `N^k`.  This file packages that block count into a polynomial in a formal replica variable
and extracts the coefficient linear in the replica count.

The construction is purely combinatorial.  In particular, it does not use partition-lattice
Möbius inversion or finite-set cumulant inversion.
-/

open scoped BigOperators

namespace Finpartition

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

/-- The replica-count polynomial associated with finite-set block weights.

Each partition contributes its block-product weight in degree equal to its number of blocks. -/
noncomputable def replicaPolynomial (κ : Finset α → R) (S : Finset α) : Polynomial R :=
  ∑ π : Finpartition S,
    Polynomial.C (partitionProduct κ π) * Polynomial.X ^ π.parts.card

/-- For nonempty support, the coefficient linear in the replica count is exactly the one-block
contribution. -/
theorem replicaPolynomial_coeff_one (κ : Finset α → R) {S : Finset α} (hS : S ≠ ∅) :
    (replicaPolynomial κ S).coeff 1 = κ S := by
  classical
  simp only [replicaPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Fintype.sum_eq_single (Finpartition.indiscrete hS) (fun π hπ => by
    have hcard : 1 ≠ π.parts.card := by
      intro h
      obtain ⟨B, hparts⟩ := Finset.card_eq_one.mp h.symm
      have hBS : B = S := by
        simpa [hparts] using π.sup_parts
      subst B
      apply hπ
      apply Finpartition.ext
      simpa using hparts
    simp [hcard])]
  simp [partitionProduct]


/-- Evaluating the replica polynomial at a natural replica number is the sum over independent
replica labelings of the blocks of every partition. Each labeling carries the partition's block
weight. -/
theorem replicaPolynomial_eval_nat_eq_sum_labelings
    (κ : Finset α → R) (S : Finset α) (n : ℕ) :
    (replicaPolynomial κ S).eval (n : R) =
      ∑ π : Finpartition S, ∑ _ : π.parts → Fin n, partitionProduct κ π := by
  classical
  rw [replicaPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp [Fintype.card_fin, nsmul_eq_mul, mul_comm]




private def fixedCardRefinementSigmaEquiv
    {S : Finset α} (k : ℕ) :
    (Σ σ : {σ : Finpartition S // σ.parts.card = k},
      {ρ : Finpartition S // ρ ≤ σ.1}) ≃
      Σ ρ : Finpartition S,
        {σ : {σ : Finpartition S // ρ ≤ σ} // σ.1.parts.card = k} where
  toFun x := ⟨x.2.1, ⟨⟨x.1.1, x.2.2⟩, x.1.2⟩⟩
  invFun x := ⟨⟨x.2.1.1, x.2.2⟩, ⟨x.1, x.2.1.2⟩⟩
  left_inv x := by
    rcases x with ⟨⟨σ, hσ⟩, ⟨ρ, hρ⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨ρ, ⟨⟨σ, hρ⟩, hσ⟩⟩
    rfl

/-- Summing products of moments over outer partitions with `k` blocks can be reindexed by the
underlying fine partition.  The multiplicity of a fine partition is the Stirling number counting
its `k`-block coarsenings. -/
theorem sum_partitionProduct_momentFromCumulant_partsCard_eq
    (κ : Finset α → R) (S : Finset α) (k : ℕ) :
    (∑ σ : {σ : Finpartition S // σ.parts.card = k},
        partitionProduct (momentFromCumulant κ) σ.1) =
      ∑ ρ : Finpartition S,
        (Nat.stirlingSecond ρ.parts.card k : R) * partitionProduct κ ρ := by
  classical
  have houter : ∀ σ : {σ : Finpartition S // σ.parts.card = k},
      partitionProduct (momentFromCumulant κ) σ.1 =
        ∑ ρ : {ρ : Finpartition S // ρ ≤ σ.1}, partitionProduct κ ρ.1 := by
    intro σ
    rw [← sum_Iic_partitionProduct_eq κ σ.1,
      Finset.sum_subtype (Finset.Iic σ.1)
        (fun ρ => (Finset.mem_Iic : ρ ∈ Finset.Iic σ.1 ↔ ρ ≤ σ.1)) (partitionProduct κ)]
  calc
    (∑ σ : {σ : Finpartition S // σ.parts.card = k},
        partitionProduct (momentFromCumulant κ) σ.1) =
        ∑ σ : {σ : Finpartition S // σ.parts.card = k},
          ∑ ρ : {ρ : Finpartition S // ρ ≤ σ.1}, partitionProduct κ ρ.1 := by
            apply Fintype.sum_congr
            intro σ
            exact houter σ
    _ = ∑ x :
        (Σ σ : {σ : Finpartition S // σ.parts.card = k},
          {ρ : Finpartition S // ρ ≤ σ.1}), partitionProduct κ x.2.1 := by
          rw [Fintype.sum_sigma]
    _ = ∑ x :
        (Σ ρ : Finpartition S,
          {σ : {σ : Finpartition S // ρ ≤ σ} // σ.1.parts.card = k}),
          partitionProduct κ x.1 := by
          refine Fintype.sum_equiv (fixedCardRefinementSigmaEquiv (S := S) k)
            (fun x => partitionProduct κ x.2.1)
            (fun x => partitionProduct κ x.1) ?_
          intro x
          rfl
    _ = ∑ ρ : Finpartition S,
        ∑ _ : {σ : {σ : Finpartition S // ρ ≤ σ} // σ.1.parts.card = k},
          partitionProduct κ ρ := by
          rw [Fintype.sum_sigma]
    _ = ∑ ρ : Finpartition S,
        (Nat.stirlingSecond ρ.parts.card k : R) * partitionProduct κ ρ := by
          apply Fintype.sum_congr
          intro ρ
          simp [card_coarsenings_with_card_parts_eq_stirlingSecond, nsmul_eq_mul]


section Ring

variable {F : Type*} [CommRing F]

/-- The replica polynomial in the descending-factorial basis.  The Stirling number of the second
kind converts the monomial replica factor for a partition into the falling-factorial basis used by
the fixed-order power-series replica polynomial. -/
private theorem replicaPolynomial_eq_sum_stirlingSecond_descPochhammer
    {α : Type*} [DecidableEq α] (κ : Finset α → F) (S : Finset α) :
    replicaPolynomial κ S =
      ∑ π : Finpartition S, ∑ k ∈ Finset.range (π.parts.card + 1),
        Polynomial.C
            ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
          descPochhammer F k := by
  classical
  rw [replicaPolynomial]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Combinatorics.X_pow_eq_sum_stirlingSecond_descPochhammer]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [mul_assoc, mul_comm]


/-- The replica polynomial in the descending-factorial basis, grouped by the number of outer
blocks.  The coefficient of the `k`-th descending factorial is the Stirling-weighted sum over all
fine partitions. -/
theorem replicaPolynomial_eq_sum_descPochhammer_stirling
    {α : Type*} [DecidableEq α] (κ : Finset α → F) (S : Finset α) :
    replicaPolynomial κ S =
      ∑ k ∈ Finset.range (S.card + 1),
        Polynomial.C
            (∑ π : Finpartition S,
              (Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
          descPochhammer F k := by
  classical
  rw [replicaPolynomial_eq_sum_stirlingSecond_descPochhammer]
  have hext : ∀ π : Finpartition S,
      (∑ k ∈ Finset.range (π.parts.card + 1),
          Polynomial.C
              ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
            descPochhammer F k) =
        ∑ k ∈ Finset.range (S.card + 1),
          Polynomial.C
              ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
            descPochhammer F k := by
    intro π
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ π.card_parts_le_card))
    intro k hkS hkπ
    have hlt : π.parts.card < k := by
      simp only [Finset.mem_range] at hkS hkπ
      exact Nat.lt_of_not_ge fun hk =>
        hkπ (Nat.lt_succ_of_le hk)
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp
  simp_rw [hext]
  change
    (∑ π ∈ (Finset.univ : Finset (Finpartition S)),
      ∑ k ∈ Finset.range (S.card + 1),
        Polynomial.C
            ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
          descPochhammer F k) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_mul]
  congr 1
  rw [← map_sum]

end Ring

end Finpartition
