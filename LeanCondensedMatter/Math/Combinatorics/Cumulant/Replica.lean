import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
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

Each partition contributes its block-product weight in degree equal to its number of blocks.
For weights depending only on block cardinality, its coefficients are the partial exponential
Bell polynomials (see Comtet, *Advanced Combinatorics*, §3.3). -/
noncomputable def replicaPolynomial (κ : Finset α → R) (S : Finset α) : Polynomial R :=
  ∑ π : Finpartition S,
    Polynomial.C (partitionProduct κ π) * Polynomial.X ^ π.parts.card

/-- For nonempty support, the coefficient linear in the replica count is exactly the one-block
contribution. -/
theorem replicaPolynomial_coeff_one (κ : Finset α → R) {S : Finset α} (hS : S ≠ ∅) :
    (replicaPolynomial κ S).coeff 1 = κ S := by
  classical
  simp only [replicaPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hone (π : Finpartition S) : 1 = π.parts.card ↔ π = indiscrete hS := by
    rw [eq_comm, π.parts_card_eq_one_iff_parts_eq_singleton, Finpartition.ext_iff, indiscrete_parts]
  simp [hone, partitionProduct]

/-- Evaluating the replica polynomial at a natural replica number is the sum over independent
replica labelings of the blocks of every partition. Each labeling carries the partition's block
weight. -/
theorem replicaPolynomial_eval_nat_eq_sum_labelings
    (κ : Finset α → R) (S : Finset α) (n : ℕ) :
    (replicaPolynomial κ S).eval (n : R) =
      ∑ π : Finpartition S, ∑ _ : π.parts → Fin n, partitionProduct κ π := by
  classical
  simp only [replicaPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp [nsmul_eq_mul, mul_comm]

/-- Summing products of moments over outer partitions with `k` blocks can be reindexed by the
underlying fine partition.  The multiplicity of a fine partition is the Stirling number counting
its `k`-block coarsenings: the upper interval is the partition lattice on the fine blocks
(Zwiernik, arXiv:1011.1722, condition (C3), pp. 21–22, for the full partition lattice). -/
theorem sum_partitionProduct_momentFromCumulant_partsCard_eq
    (κ : Finset α → R) (S : Finset α) (k : ℕ) :
    (∑ σ : {σ : Finpartition S // σ.parts.card = k},
        partitionProduct (momentFromCumulant κ) σ.1) =
      ∑ ρ : Finpartition S,
        (Nat.stirlingSecond ρ.parts.card k : R) * partitionProduct κ ρ := by
  classical
  have hIic (σ : Finpartition S) :
      partitionProduct (momentFromCumulant κ) σ =
        ∑ ρ : Finpartition S, if ρ ≤ σ then partitionProduct κ ρ else 0 := by
    simpa only [Finset.mem_Iic, sum_Iic_partitionProduct_eq] using
      (Finset.sum_ite_mem_eq (Finset.Iic σ) (partitionProduct κ)).symm
  simp_rw [hIic]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro ρ
  -- Keep the outer partition indexed by its block count and count just the fiber above ρ.
  let e : {σ : {σ : Finpartition S // σ.parts.card = k} // ρ ≤ σ.1} ≃
      {σ : {σ : Finpartition S // ρ ≤ σ} // σ.1.parts.card = k} :=
    ⟨fun σ => ⟨⟨σ.1.1, σ.2⟩, σ.1.2⟩, fun σ => ⟨⟨σ.1.1, σ.2⟩, σ.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    Fintype.card_congr e, card_coarsenings_with_card_parts_eq_stirlingSecond]


section Ring

variable {F : Type*} [CommRing F]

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
  simp only [replicaPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (S.card + 1))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Combinatorics.X_pow_eq_sum_stirlingSecond_descPochhammer, Finset.mul_sum]
  simp only [map_mul, mul_assoc, mul_left_comm (Polynomial.C (partitionProduct κ π))]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ π.card_parts_le_card)) ?_
  intro k _ hk
  have hlt : π.parts.card < k := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hk
  simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

end Ring

end Finpartition
