import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Weighted partition sums and triangular inversion

The weighted sum of products over the blocks of finite partitions is defined over a
commutative semiring. With unit top coefficients on nonempty supports, it is triangular
and injective there if addition is cancellative. Over a commutative ring its inverse
is obtained by recursion on strict subsets, fixing the recovered empty value to zero.
The empty-partition coefficient is independent of the inverse.

This construction requires neither the ordinary moment transform nor the
partition-lattice Möbius formula. The map on finite-set functions is generally nonlinear:
only the single-block term is linear in the full-support value. Unit top coefficients suffice
for triangular inversion; they do not imply an ordinary incidence-algebra Möbius formula.
The ordinary moment–cumulant relation (Speed, 1983, https://doi.org/10.1111/j.1467-842X.1983.tb00391.x)
is the unit-weight specialization, whereas the fermionic source cumulant uses signed weights.
-/

open scoped BigOperators

namespace Finpartition

section Semiring

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

/-- Sum over all partitions of a finite support, with a partition-dependent coefficient
multiplying the product of an arbitrary finite-set function over the blocks. -/
noncomputable def weightedPartitionSum
    (partitionWeight : ∀ S : Finset α, Finpartition S → R)
    (f : Finset α → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, partitionWeight S π * partitionProduct f π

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
  rw [weightedPartitionSum, Fintype.sum_eq_add_sum_subtype_ne _ ⊤,
    hTop, partitionProduct_top hS, one_mul, add_comm]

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

/-- Unit-top weighted partition sums on nonempty subsets of `S` determine the input on `S`
by additive cancellation. The transform never reads an empty block. -/
theorem eq_on_nonempty_of_weightedPartitionSum_eq [IsLeftCancelAdd R]
    (w : ∀ S : Finset α, Finpartition S → R)
    (hTop : ∀ S : Finset α, S ≠ ∅ → w S ⊤ = 1)
    (κ κ' : Finset α → R) {S : Finset α}
    (hMoments : ∀ T ≤ S, T ≠ ∅ →
      weightedPartitionSum w κ T = weightedPartitionSum w κ' T)
    (hS : S ≠ ∅) : κ S = κ' S := by
  classical
  revert hMoments hS
  refine Finset.strongInductionOn S ?_
  intro S ih hMoments hS
  have hprod (π : Finpartition S) (hne : π ≠ ⊤) :
      partitionProduct κ π = partitionProduct κ' π := by
    exact Finset.prod_congr rfl fun B hB =>
      ih B (part_ssubset_of_ne_top π hne hB)
        (fun T hT => hMoments T (hT.trans (π.le hB))) (π.ne_bot hB)
  have hrest :
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) =
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ' π.1) := by
    exact Finset.sum_congr rfl fun π _ =>
      congrArg (fun z => w S π.1 * z) (hprod π.1 π.2)
  have hsource := hMoments S le_rfl hS
  rw [weightedPartitionSum_eq_sum_proper_add_top w κ S hS (hTop S hS),
    weightedPartitionSum_eq_sum_proper_add_top w κ' S hS (hTop S hS),
    hrest] at hsource
  exact add_left_cancel hsource

end Semiring

section Ring

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Recursive inverse of a unit-top partition-weighted moment transform.
The empty-set connected contribution is set to zero; the corresponding
moment is determined by the empty-partition weight. -/
noncomputable def weightedCumulantFromMoment
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R) : Finset α → R := by
  classical
  let wf : WellFounded (fun T S : Finset α => T ⊂ S) := inferInstance
  exact wf.fix (fun S ih =>
    if S = ∅ then 0
    else M S -
      ∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 *
          ∏ B : π.1.parts,
            ih (B : Finset α) (part_ssubset_of_ne_top π.1 π.2 B.2))

@[simp]
theorem weightedCumulantFromMoment_empty
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R) :
    weightedCumulantFromMoment w M ∅ = 0 := by
  classical
  unfold weightedCumulantFromMoment
  rw [WellFounded.fix_eq]
  simp

/-- The recursive inverse is the moment minus its proper-partition terms. -/
theorem weightedCumulantFromMoment_eq_sub_properPartitions
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅) :
    weightedCumulantFromMoment w M S =
      M S -
        ∑ π : {π : Finpartition S // π ≠ ⊤},
          w S π.1 *
            partitionProduct (weightedCumulantFromMoment w M) π.1 := by
  classical
  unfold weightedCumulantFromMoment
  rw [WellFounded.fix_eq]
  simp only [hS, ite_false]
  congr 1
  exact Finset.sum_congr rfl fun π _ =>
    congrArg (fun z : R => w S π.1 * z)
      (Finset.prod_coe_sort π.1.parts (weightedCumulantFromMoment w M))

/-- Reconstruction recovers every nonempty input value. At empty support it gives the
empty-partition coefficient, regardless of the input's empty value. -/
theorem weightedPartitionSum_weightedCumulantFromMoment
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R)
    (hTop : ∀ S : Finset α, S ≠ ∅ → w S ⊤ = 1)
    (S : Finset α) :
    weightedPartitionSum w (weightedCumulantFromMoment w M) S =
      if S = ∅ then w S ⊤ else M S := by
  classical
  let κ := weightedCumulantFromMoment w M
  by_cases hS : S = ∅
  · subst S
    simp
  · rw [ite_eq_right hS]
    have hrec := weightedCumulantFromMoment_eq_sub_properPartitions w M S hS
    change κ S = M S -
      ∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1 at hrec
    rw [weightedPartitionSum_eq_sum_proper_add_top w κ S hS (hTop S hS)]
    rw [hrec, add_comm, sub_add_cancel]

/-- Nonempty moment identities uniquely determine the zero-empty recursive inverse. -/
theorem weightedCumulantFromMoment_eq_of_moment_eq
    (w : ∀ S : Finset α, Finpartition S → R)
    (M κ : Finset α → R)
    (hTop : ∀ S : Finset α, S ≠ ∅ → w S ⊤ = 1)
    (hκ : κ ∅ = 0)
    (hMoments : ∀ S : Finset α, S ≠ ∅ → M S = weightedPartitionSum w κ S) :
    weightedCumulantFromMoment w M = κ := by
  funext S
  by_cases hS : S = ∅
  · rw [hS, weightedCumulantFromMoment_empty, hκ]
  · exact eq_on_nonempty_of_weightedPartitionSum_eq w hTop _ _
      (fun T _ hT => by
        rw [weightedPartitionSum_weightedCumulantFromMoment w M hTop T,
          ite_eq_right hT, hMoments T hT]) hS

/-- The inverse weighted moment transform commutes with multiplication by element weights. -/
theorem weightedCumulantFromMoment_mul_elementWeights
    (w : ∀ S : Finset α, Finpartition S → R) (a : α → R) (M : Finset α → R)
    (hTop : ∀ S : Finset α, S ≠ ∅ → w S ⊤ = 1) :
    weightedCumulantFromMoment w (fun S => (∏ x ∈ S, a x) * M S) =
      fun S => (∏ x ∈ S, a x) * weightedCumulantFromMoment w M S := by
  apply weightedCumulantFromMoment_eq_of_moment_eq w _ _ hTop
  · simp
  · intro S hS
    rw [weightedPartitionSum_mul_elementWeights,
      weightedPartitionSum_weightedCumulantFromMoment w M hTop S, ite_eq_right hS]

end Ring

end Finpartition
