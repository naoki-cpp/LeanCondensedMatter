import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.header false

/-!
# Inversion of a partition-weighted finite-set moment transform

The partition weight is arbitrary except that the single-block partition
has weight one. Thus the transform is triangular in strict subsets, with
unit diagonal, and has a unique inverse once the empty-set moment is fixed.

Unlike ordinary moment–cumulant inversion, this does not use the unsigned
partition-lattice Möbius function: an arbitrary partition-dependent weight
need not be multiplicative under refinement.
-/

open scoped BigOperators

namespace Finpartition

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Unit-top weighted moments determine all nonempty connected weights. The empty-set
connected value is invisible to the transform because partition blocks are nonempty. -/
theorem eq_on_nonempty_of_weightedMomentFromCumulant_eq
    (w : ∀ S : Finset α, Finpartition S → R)
    (hTop : ∀ S : Finset α, w S ⊤ = 1)
    (κ κ' : Finset α → R)
    (hMoments : ∀ S : Finset α, S ≠ ∅ →
      weightedMomentFromCumulant w κ S =
        weightedMomentFromCumulant w κ' S) :
    ∀ S : Finset α, S ≠ ∅ → κ S = κ' S := by
  classical
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  have hprod (π : Finpartition S) (hne : π ≠ ⊤) :
      partitionProduct κ π = partitionProduct κ' π := by
    unfold partitionProduct
    apply Finset.prod_congr rfl
    intro B hB
    exact ih B (part_ssubset_of_ne_top π hne hB) (π.ne_bot hB)
  have hrest :
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) =
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ' π.1) := by
    apply Finset.sum_congr rfl
    intro π _
    rw [hprod π.1 π.2]
  have hsource := hMoments S hS
  rw [weightedMomentFromCumulant_eq_sum_proper_add_top w κ S hS (hTop S),
    weightedMomentFromCumulant_eq_sum_proper_add_top w κ' S hS (hTop S),
    hrest] at hsource
  exact add_left_cancel hsource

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
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg (fun z : R => w S π.1 * z)
  change (∏ B : π.1.parts,
      weightedCumulantFromMoment w M (B : Finset α)) =
    partitionProduct (weightedCumulantFromMoment w M) π.1
  exact Finset.prod_coe_sort π.1.parts (weightedCumulantFromMoment w M)

/-- A unit-top weighted moment transform reconstructs the original
normalized moments from its recursively defined connected weights. -/
theorem weightedMomentFromCumulant_weightedCumulantFromMoment
    (w : ∀ S : Finset α, Finpartition S → R)
    (M : Finset α → R)
    (hTop : ∀ S : Finset α, w S ⊤ = 1)
    (hEmpty : M ∅ = 1)
    (S : Finset α) :
    weightedMomentFromCumulant w (weightedCumulantFromMoment w M) S = M S := by
  classical
  let κ := weightedCumulantFromMoment w M
  by_cases hS : S = ∅
  · subst S
    rw [weightedMomentFromCumulant_empty, hTop]
    exact hEmpty.symm
  · have hrec := weightedCumulantFromMoment_eq_sub_properPartitions w M S hS
    change κ S = M S -
      ∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1 at hrec
    rw [weightedMomentFromCumulant_eq_sum_proper_add_top w κ S hS (hTop S)]
    rw [hrec, add_comm, sub_add_cancel]

/-- A normalized moment identity uniquely identifies the recursive inverse
with any proposed connected function vanishing at the empty set. -/
theorem weightedCumulantFromMoment_eq_of_moment_eq
    (w : ∀ S : Finset α, Finpartition S → R)
    (M κ : Finset α → R)
    (hTop : ∀ S : Finset α, w S ⊤ = 1)
    (hκ : κ ∅ = 0)
    (hMoments : ∀ S : Finset α, M S = weightedMomentFromCumulant w κ S) :
    weightedCumulantFromMoment w M = κ := by
  have hEmpty : M ∅ = 1 := by rw [hMoments ∅, weightedMomentFromCumulant_empty, hTop]
  funext S
  by_cases hS : S = ∅
  · rw [hS, weightedCumulantFromMoment_empty, hκ]
  · exact eq_on_nonempty_of_weightedMomentFromCumulant_eq w hTop _ _
      (fun T _ => (weightedMomentFromCumulant_weightedCumulantFromMoment
        w M hTop hEmpty T).trans (hMoments T)) S hS

/-- The inverse weighted moment transform commutes with multiplication by element weights. -/
theorem weightedCumulantFromMoment_mul_elementWeights
    (w : ∀ S : Finset α, Finpartition S → R) (a : α → R) (M : Finset α → R)
    (hTop : ∀ S : Finset α, w S ⊤ = 1) (hEmpty : M ∅ = 1) :
    weightedCumulantFromMoment w (fun S => (∏ x ∈ S, a x) * M S) =
      fun S => (∏ x ∈ S, a x) * weightedCumulantFromMoment w M S := by
  apply weightedCumulantFromMoment_eq_of_moment_eq w _ _ hTop
  · simp
  · intro S
    rw [weightedMomentFromCumulant_mul_elementWeights,
      weightedMomentFromCumulant_weightedCumulantFromMoment w M hTop hEmpty]

end Finpartition
