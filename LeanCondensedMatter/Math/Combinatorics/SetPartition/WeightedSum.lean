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
commutative semiring. Cancellable top coefficients on nonempty supports and cancellative
addition suffice for injectivity there. Over a commutative ring with unit top coefficients its inverse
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
  simp [partitionProduct, show (default : Finpartition (∅ : Finset α)) = ⊤ from
    Subsingleton.elim _ _, show (⊤ : Finpartition (∅ : Finset α)).parts = ∅ by simp]

/-- The top term alone depends on the full nonempty support. Its coefficient is arbitrary. -/
theorem weightedPartitionSum_eq_sum_proper_add_top
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅) :
    weightedPartitionSum w κ S =
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) + w S ⊤ * κ S := by
  classical
  rw [weightedPartitionSum, Fintype.sum_eq_add_sum_subtype_ne _ ⊤,
    partitionProduct_top hS, add_comm]

/-- If the block values vanish on nonempty proper subsets, only the top term remains.
Its coefficient is arbitrary, and the empty block value is never used. -/
theorem weightedPartitionSum_eq_of_proper_zero
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅)
    (hzero : ∀ B : Finset α, B ⊂ S → B.Nonempty → κ B = 0) :
    weightedPartitionSum w κ S = w S ⊤ * κ S := by
  classical
  rw [weightedPartitionSum_eq_sum_proper_add_top w κ S hS, Finset.sum_eq_zero, zero_add]
  intro π _
  obtain ⟨B, hB⟩ := (Finpartition.parts_nonempty_iff (P := π.1)).2 hS
  have hz := hzero B (part_ssubset_of_ne_top π.1 π.2 hB) (π.1.nonempty_of_mem_parts hB)
  rw [partitionProduct, Finset.prod_eq_zero hB hz, mul_zero]

/-- A partition of an odd support has an odd block, so its block product vanishes
when its odd block values do. No assumption on the partition weight is needed. -/
theorem partitionProduct_eq_zero_of_odd {S : Finset α} (π : Finpartition S)
    (f : Finset α → R) (hS : ¬ Even S.card)
    (hf : ∀ B ∈ π.parts, ¬ Even B.card → f B = 0) : partitionProduct f π = 0 := by
  classical
  obtain ⟨B, hB, hodd⟩ : ∃ B ∈ π.parts, ¬ Even B.card := by
    by_contra! h
    exact hS (π.sum_card_parts ▸ Finset.even_sum (fun B : Finset α => B.card) h)
  exact Finset.prod_eq_zero hB (hf B hB hodd)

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

/-- On nonempty supports, cancel equal proper-block contributions and then the top weight.
The top weight need not be invertible, and the transform never reads an empty block. -/
theorem eq_on_nonempty_of_weightedPartitionSum_eq [IsLeftCancelAdd R]
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ κ' : Finset α → R) {S : Finset α}
    (hTop : ∀ T ≤ S, T ≠ ∅ → IsLeftRegular (w T ⊤))
    (hMoments : ∀ T ≤ S, T ≠ ∅ →
      weightedPartitionSum w κ T = weightedPartitionSum w κ' T)
    (hS : S ≠ ∅) : κ S = κ' S := by
  classical
  revert hTop hMoments hS
  refine Finset.strongInductionOn S ?_
  intro S ih hTop hMoments hS
  have h := hMoments S le_rfl hS
  rw [weightedPartitionSum_eq_sum_proper_add_top w κ S hS,
    weightedPartitionSum_eq_sum_proper_add_top w κ' S hS] at h
  apply hTop S le_rfl hS
  refine add_left_cancel (h.trans (congrArg (· + w S ⊤ * κ' S) ?_))
  refine Finset.sum_congr rfl fun π _ => congrArg (w S π.1 * ·) ?_
  exact Finset.prod_congr rfl fun B hB =>
    (ih B (part_ssubset_of_ne_top π.1 π.2 hB)
      (fun T hT => hTop T (hT.trans (π.1.le hB)))
      (fun T hT => hMoments T (hT.trans (π.1.le hB))) (π.1.ne_bot hB)).symm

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
  simp only [hS, ite_false, partitionProduct, Finset.prod_coe_sort]

/-- Triangular inversion preserves vanishing on odd supports, even for arbitrary
partition weights. Proper partitions of an odd support contain an odd strict subblock. -/
theorem weightedCumulantFromMoment_eq_zero_of_odd
    (w : ∀ S : Finset α, Finpartition S → R) (M : Finset α → R)
    (hM : ∀ T, ¬ Even T.card → M T = 0) (S : Finset α) (hS : ¬ Even S.card) :
    weightedCumulantFromMoment w M S = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hne : S ≠ ∅ := fun h => hS (by simp [h])
    rw [weightedCumulantFromMoment_eq_sub_properPartitions w M S hne, hM S hS,
      Finset.sum_eq_zero, sub_zero]
    intro π _
    exact mul_eq_zero_of_right _ (partitionProduct_eq_zero_of_odd π.1 _ hS
      (fun B hB => ih B (part_ssubset_of_ne_top π.1 π.2 hB)))

/-- Reconstruction recovers every nonempty input value. At empty support it gives the
empty-partition coefficient, regardless of the input's empty value. -/
theorem weightedPartitionSum_weightedCumulantFromMoment
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R)
    (S : Finset α) (hTop : S ≠ ∅ → w S ⊤ = 1) :
    weightedPartitionSum w (weightedCumulantFromMoment w M) S =
      if S = ∅ then w S ⊤ else M S := by
  classical
  by_cases hS : S = ∅
  · subst S
    simp
  · rw [ite_eq_right hS,
      weightedPartitionSum_eq_sum_proper_add_top w _ S hS, hTop hS, one_mul,
      weightedCumulantFromMoment_eq_sub_properPartitions w M S hS, add_comm, sub_add_cancel]

/-- The inverse at `S` only needs the moment relation on its nonempty subsets.
In particular, no top-weight constraint is imposed outside this principal ideal. -/
theorem weightedCumulantFromMoment_eq_of_moment_eq
    (w : ∀ S : Finset α, Finpartition S → R)
    (M κ : Finset α → R) (S : Finset α)
    (hTop : ∀ T ⊆ S, T ≠ ∅ → w T ⊤ = 1)
    (hκ : κ ∅ = 0)
    (hMoments : ∀ T ⊆ S, T ≠ ∅ → M T = weightedPartitionSum w κ T) :
    weightedCumulantFromMoment w M S = κ S := by
  by_cases hS : S = ∅
  · rw [hS, weightedCumulantFromMoment_empty, hκ]
  · exact eq_on_nonempty_of_weightedPartitionSum_eq w _ _
      (fun T hT hne => by rw [hTop T hT hne]; exact isRegular_one.left)
      (fun T hT hne => by
        rw [weightedPartitionSum_weightedCumulantFromMoment w M T (hTop T hT),
          ite_eq_right hne, hMoments T hT hne]) hS

/-- Element weights factor through the cumulant recursion for arbitrary partition weights.
Only proper partitions occur in the recursion, so the top coefficient is irrelevant. -/
theorem weightedCumulantFromMoment_mul_elementWeights
    (w : ∀ S : Finset α, Finpartition S → R) (a : α → R) (M : Finset α → R) :
    weightedCumulantFromMoment w (fun S => (∏ x ∈ S, a x) * M S) =
      fun S => (∏ x ∈ S, a x) * weightedCumulantFromMoment w M S := by
  classical
  funext S
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases eq_or_ne S ∅ with rfl | hS
  · simp
  rw [weightedCumulantFromMoment_eq_sub_properPartitions w _ S hS,
    weightedCumulantFromMoment_eq_sub_properPartitions w M S hS,
    mul_sub, Finset.mul_sum]
  apply congrArg ((∏ x ∈ S, a x) * M S - ·)
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm (∏ x ∈ S, a x) (w S π.1)]
  apply congrArg (w S π.1 * ·)
  unfold partitionProduct
  rw [← π.1.prod_prod_parts a, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun B hB => ih B (part_ssubset_of_ne_top π.1 π.2 hB)

end Ring

end Finpartition
