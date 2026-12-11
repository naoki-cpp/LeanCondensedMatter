import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement
import LeanCondensedMatter.Math.Combinatorics.SetPartition.DistinguishedBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Finite-set moment transform on the partition lattice

The moment transform only uses finite sums and products, so it is defined over a commutative
semiring. Möbius inversion, which needs additive inverses, lives separately in
`Combinatorics/Cumulant/Inversion.lean`.

`weightedPartitionSum` is the common weighted sum of block products over all partitions.
Unit coefficients recover the ordinary moment; Möbius coefficients give the nonempty cumulant
formula. Arbitrary coefficients need not define a normalized moment or an invertible transform.
-/

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

namespace Finpartition

/-- Sum over all partitions of a finite support, with a partition-dependent coefficient
multiplying the product of an arbitrary finite-set function over the blocks. -/
noncomputable def weightedPartitionSum
    (partitionWeight : ∀ S : Finset α, Finpartition S → R)
    (f : Finset α → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, partitionWeight S π * partitionProduct f π

/-- The ordinary moment transform is the unit-weight specialization. -/
noncomputable def momentFromCumulant (κ : Finset α → R) (S : Finset α) : R :=
  weightedPartitionSum (fun _ _ => 1) κ S

/-- The ordinary moment is the sum of cumulant products over all partitions. -/
theorem momentFromCumulant_eq_sum (κ : Finset α → R) (S : Finset α) :
    momentFromCumulant κ S = ∑ π : Finpartition S, partitionProduct κ π := by
  simp [momentFromCumulant, weightedPartitionSum]


/-- The weighted partition sum on the empty support is its coefficient on the unique
(top) empty partition. The empty block product is one, irrespective of the input's empty value.

In particular, a signed moment transform is normalized as soon as its
empty-partition sign is one. -/
@[simp]
theorem weightedPartitionSum_empty
    (partitionWeight : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R) :
    weightedPartitionSum partitionWeight κ ∅ =
      partitionWeight ∅ ⊤ := by
  classical
  letI : Unique (Finpartition (∅ : Finset α)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
  rw [weightedPartitionSum, Fintype.sum_unique]
  have htop : (default : Finpartition (∅ : Finset α)) = ⊤ :=
    Subsingleton.elim _ _
  have hparts : (⊤ : Finpartition (∅ : Finset α)).parts = ∅ := by simp
  simp only [htop]
  simp [partitionProduct, hparts]

/-- The moment transform is normalized to `1` on the empty set, independently of the input
cumulant value at the empty set. -/
@[simp]
theorem momentFromCumulant_empty (κ : Finset α → R) :
    momentFromCumulant κ ∅ = 1 := by
  exact weightedPartitionSum_empty (fun _ _ => 1) κ


/-- With unit top coefficient, the single-block term contributes the input on the full
nonempty support; all remaining terms involve proper subsets. -/
theorem weightedPartitionSum_eq_sum_proper_add_top
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅)
    (hTop : w S ⊤ = 1) :
    weightedPartitionSum w κ S =
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) + κ S := by
  classical
  let f : Finpartition S → R := fun π => w S π * partitionProduct κ π
  change (∑ π : Finpartition S, f π) = _
  have htop : f (⊤ : Finpartition S) = κ S := by
    change w S ⊤ * partitionProduct κ (⊤ : Finpartition S) = κ S
    rw [hTop, partitionProduct_top hS, one_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne f ⊤, htop, add_comm]

/-- Vanishing on all proper subsets reduces the weighted partition sum to its top term. -/
theorem weightedPartitionSum_eq_of_proper_zero
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅)
    (hTop : w S ⊤ = 1)
    (hzero : ∀ B : Finset α, B ⊂ S → κ B = 0) :
    weightedPartitionSum w κ S = κ S := by
  classical
  rw [weightedPartitionSum_eq_sum_proper_add_top w κ S hS hTop]
  have hrest :
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) = 0 := by
    apply Finset.sum_eq_zero
    intro π _
    obtain ⟨B, hB⟩ := (Finpartition.parts_nonempty_iff (P := π.1)).2 hS
    have hproper : B ⊂ S := part_ssubset_of_ne_top π.1 π.2 hB
    have hprod : partitionProduct κ π.1 = 0 := by
      unfold partitionProduct
      exact Finset.prod_eq_zero hB (hzero B hproper)
    rw [hprod, mul_zero]
  rw [hrest, zero_add]

/-- Multiplying each block value by the product of its element weights
multiplies the weighted partition sum by the product over its support.
The partition weight is arbitrary; no restriction on the element weights
(such as nonvanishing) is needed. -/
theorem weightedPartitionSum_mul_elementWeights
    (w : ∀ S : Finset α, Finpartition S → R)
    (a : α → R) (κ : Finset α → R) (S : Finset α) :
    weightedPartitionSum w
        (fun B => (∏ x ∈ B, a x) * κ B) S =
      (∏ x ∈ S, a x) * weightedPartitionSum w κ S := by
  classical
  unfold weightedPartitionSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [partitionProduct, Finset.prod_mul_distrib, prod_prod_parts]
  ac_rfl

/-- The moment sum splits by the block containing a distinguished element. -/
theorem momentFromCumulant_eq_sum_blockContaining (κ : Finset α → R)
    {s : Finset α} {a : α} (ha : a ∈ s) :
    momentFromCumulant κ s =
      ∑ B : BlockContaining s a,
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
    have hsmall (B : BlockContaining s a) :
        momentFromCumulant (fun T : Finset α => f T.card) (s \ B.1) =
          g (s \ B.1).card :=
      ih _ (Finset.sdiff_ssubset B.2.1 ⟨a, B.2.2⟩)
    simp_rw [hsmall]
    rw [sum_blockContaining_card_mul ha f g]
    let n := s.card - 1
    have hcard : s.card = n + 1 := by
      have := Finset.card_pos.mpr ⟨a, ha⟩
      dsimp [n]
      omega
    rw [hcard]
    simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using (hstep n).symm


end Finpartition
