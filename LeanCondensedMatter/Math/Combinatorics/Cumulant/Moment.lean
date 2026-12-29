import LeanCondensedMatter.Math.Combinatorics.SetPartition.WeightedSum
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement
import LeanCondensedMatter.Math.Combinatorics.SetPartition.DistinguishedBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Finite-set moment transform on the partition lattice

The moment transform only uses finite sums and products, so it is defined over a commutative
semiring. Möbius inversion, which needs additive inverses, lives separately in
`Combinatorics/Cumulant/Inversion.lean`.

The ordinary moment specializes `SetPartition.WeightedSum` to unit coefficients. This module
contains the resulting moment identities and distinguished-block recurrence.
-/

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

namespace Finpartition

/-- The ordinary moment transform is the unit-weight specialization. -/
noncomputable def momentFromCumulant (κ : Finset α → R) (S : Finset α) : R :=
  weightedPartitionSum (fun _ _ => 1) κ S

/-- The ordinary moment is the sum of cumulant products over all partitions. -/
theorem momentFromCumulant_eq_sum (κ : Finset α → R) (S : Finset α) :
    momentFromCumulant κ S = ∑ π : Finpartition S, partitionProduct κ π := by
  simp [momentFromCumulant, weightedPartitionSum]

/-- The moment transform is normalized to `1` on the empty set, independently of the input
cumulant value at the empty set. -/
@[simp]
theorem momentFromCumulant_empty (κ : Finset α → R) :
    momentFromCumulant κ ∅ = 1 := by
  exact weightedPartitionSum_empty (fun _ _ => 1) κ

/-- The moment sum splits by the block containing a distinguished element. -/
theorem momentFromCumulant_eq_sum_blockContaining (κ : Finset α → R)
    {s : Finset α} {a : α} (ha : a ∈ s) :
    momentFromCumulant κ s =
      ∑ B : Set.Icc ({a} : Finset α) s,
        κ B.1 * momentFromCumulant κ (s \ B.1) := by
  classical
  rw [momentFromCumulant_eq_sum, ← Equiv.sum_comp (distinguishedBlockEquiv s a ha).symm,
    Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro B
  simp_rw [partitionProduct_distinguishedBlockEquiv_symm κ ha]
  rw [← Finset.mul_sum, momentFromCumulant_eq_sum]

/-- Sum of block products over refinements factors into blockwise moments. -/
theorem sum_Iic_partitionProduct_eq (κ : Finset α → R) {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, partitionProduct κ ρ) = partitionProduct (momentFromCumulant κ) π := by
  classical
  calc
    _ = ∏ B : π.parts, momentFromCumulant κ (B : Finset α) := by
      simp_rw [momentFromCumulant_eq_sum]
      apply sum_Iic_eq_prod_sum_of_bind π (partitionProduct κ)
        (fun _ q => partitionProduct κ q)
      intro Q
      rw [partitionProduct_bind, ← Finset.univ_eq_attach]
    _ = _ := Finset.prod_coe_sort π.parts (momentFromCumulant κ)

/-- A cardinality-indexed sequence satisfying the distinguished-block recurrence is the
finite-set moment transform of its block weights. -/
theorem momentFromCumulant_eq_of_card_recurrence
    (f g : ℕ → R) (hzero : g 0 = 1)
    (hstep : ∀ n, g (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * f (j + 1) * g (n - j)) (s : Finset α) :
    momentFromCumulant (fun T : Finset α => f T.card) s = g s.card := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s = ∅
  · subst s
    simp [hzero]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    rw [momentFromCumulant_eq_sum_blockContaining _ ha]
    have hsmall (B : Set.Icc ({a} : Finset α) s) :
        momentFromCumulant (fun T : Finset α => f T.card) (s \ B.1) =
          g (s \ B.1).card :=
      ih _ (Finset.sdiff_ssubset B.2.2 ⟨a, Finset.singleton_subset_iff.mp B.2.1⟩)
    simp_rw [hsmall]
    rw [sum_blockContaining_card_mul ha f g]
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    let n := s.card - 1
    have hcard : s.card = n + 1 := by
      dsimp [n]
      omega
    rw [hcard]
    simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using (hstep n).symm

end Finpartition
