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
  rw [Fintype.sum_eq_single (Finpartition.indiscrete hS) (fun π hπ => by
    have hcard : 1 ≠ π.parts.card := by
      intro h
      apply hπ
      apply Finpartition.ext
      simpa using (π.parts_card_eq_one_iff_parts_eq_singleton.mp h.symm)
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
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun σ : Finpartition S => σ.parts.card = k))
    (fun σ => by simp) (partitionProduct (momentFromCumulant κ))]
  have hIic (σ : Finpartition S) :
      (∑ ρ ∈ Finset.Iic σ, partitionProduct κ ρ) =
        ∑ ρ : Finpartition S, if ρ ≤ σ then partitionProduct κ ρ else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ρ
    simp
  simp_rw [← sum_Iic_partitionProduct_eq κ, hIic]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro ρ
  rw [← Finset.sum_filter]
  have hf :
      ((Finset.univ.filter (fun σ : Finpartition S => σ.parts.card = k)).filter
        (fun σ => ρ ≤ σ)) = (Finset.Ici ρ).filter (fun σ => σ.parts.card = k) := by
    ext σ
    simp [and_comm]
  rw [hf, Finset.sum_filter,
    Finset.sum_subtype (Finset.Ici ρ)
      (fun σ => (Finset.mem_Ici : σ ∈ Finset.Ici ρ ↔ ρ ≤ σ))
      (fun σ => if σ.parts.card = k then partitionProduct κ ρ else 0),
    ← Finset.sum_filter,
    Finset.sum_subtype
      (p := fun σ : {σ : Finpartition S // ρ ≤ σ} => σ.1.parts.card = k)
      (F := inferInstance)
      (Finset.univ.filter (fun σ : {σ : Finpartition S // ρ ≤ σ} => σ.1.parts.card = k))
      (fun σ => by simp) (fun _ => partitionProduct κ ρ)]
  simp [card_coarsenings_with_card_parts_eq_stirlingSecond, nsmul_eq_mul]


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
  rw [replicaPolynomial]
  trans ∑ π : Finpartition S, ∑ k ∈ Finset.range (S.card + 1),
    Polynomial.C ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
      descPochhammer F k
  · apply Finset.sum_congr rfl
    intro π _
    rw [Combinatorics.X_pow_eq_sum_stirlingSecond_descPochhammer, Finset.mul_sum]
    calc
      _ = ∑ k ∈ Finset.range (π.parts.card + 1),
          Polynomial.C ((Nat.stirlingSecond π.parts.card k : F) * partitionProduct κ π) *
            descPochhammer F k := by
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_assoc, mul_comm]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ π.card_parts_le_card))
        intro k _ hk
        have hlt : π.parts.card < k := by
          simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hk
        rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
        simp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_mul]
  congr 1
  rw [← map_sum]

end Ring

end Finpartition
