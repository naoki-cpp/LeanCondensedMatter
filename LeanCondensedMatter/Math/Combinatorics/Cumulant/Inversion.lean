import LeanCondensedMatter.Math.Combinatorics.SetPartition.WeightedSum
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

set_option linter.style.header false

/-!
# Moment–cumulant inversion on the partition lattice

The finite-set moment transform is defined over commutative semirings in
`Combinatorics/Cumulant/Moment.lean`. This module adds the Möbius-inverse cumulant transform and the
pointwise inversion theorems, which require a commutative ring. Their low-level pointwise inversion
requires a nonempty finite set. The empty moment is one, while the empty cumulant is zero,
as in the partition-weighted inverse and the formal-log convention. The moment–cumulant equivalence
below enforces these distinct boundary values. See Speed, Aust. J. Stat. 25 (1983), 378–388.
The same inversion identifies the cumulants of a multiplicatively weighted object family with
its connected-object weights.
-/

open IncidenceAlgebra

variable {α R : Type*} [DecidableEq α] [CommRing R]

namespace Finpartition

/-- Cumulant transform obtained by Möbius inversion on nonempty partition supports,
with zero empty-set value (the constant coefficient of a normalized formal logarithm). -/
noncomputable def cumulantFromMoment (m : Finset α → R) (S : Finset α) : R :=
  if S = ∅ then 0 else weightedPartitionSum (fun _ π => mu R π ⊤) m S

/-- The empty cumulant vanishes independently of the input moment function. -/
@[simp]
theorem cumulantFromMoment_empty (m : Finset α → R) :
    cumulantFromMoment m ∅ = 0 := by
  simp [cumulantFromMoment]

/-- Pointwise Möbius inversion, away from the empty finite set. -/
theorem cumulantFromMoment_momentFromCumulant (κ : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    cumulantFromMoment (momentFromCumulant κ) S = κ S := by
  classical
  have hmain := moebius_inversion_bot (α := Finpartition S)
    (fun π => partitionProduct κ π) (fun σ => ∑ π ∈ Finset.Iic σ, partitionProduct κ π)
    (fun _ => rfl) (⊤ : Finpartition S)
  rw [Finset.Iic_top] at hmain
  rw [partitionProduct_top hS κ] at hmain
  rw [hmain, cumulantFromMoment, ite_eq_right (show S ≠ ∅ from hS),
    weightedPartitionSum]
  exact Finset.sum_congr rfl fun π _ => by rw [sum_Iic_partitionProduct_eq κ π]

/-- Reverse pointwise inversion, by triangular uniqueness of the unit-top Möbius-weighted
transform. The empty-set value of the input moment is immaterial. -/
theorem momentFromCumulant_cumulantFromMoment (m : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    momentFromCumulant (cumulantFromMoment m) S = m S := by
  refine eq_on_nonempty_of_weightedPartitionSum_eq
    (fun _ π => mu R π ⊤) (momentFromCumulant (cumulantFromMoment m)) m
    (fun _ _ _ => by rw [mu_self]; exact isRegular_one.left) ?_ hS
  intro T _ hT
  simpa only [cumulantFromMoment, ite_eq_right (show T ≠ ∅ from hT)] using
    (cumulantFromMoment_momentFromCumulant (cumulantFromMoment m) hT)

/-- Refinement sums of cumulant products recover moment products. Only nonempty
blocks occur, even for the empty partition, so no normalization of `m ∅` is needed. -/
theorem sum_Iic_partitionProduct_cumulantFromMoment (m : Finset α → R)
    {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, partitionProduct (cumulantFromMoment m) ρ) = partitionProduct m π := by
  rw [sum_Iic_partitionProduct_eq]
  exact Finset.prod_congr rfl fun _ h => momentFromCumulant_cumulantFromMoment m (π.ne_bot h)

/-- Möbius-weighted refinement sums factor into blockwise cumulants. -/
theorem sum_Iic_mu_partitionProduct_eq (m : Finset α → R)
    {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, mu R ρ π * partitionProduct m ρ) =
      partitionProduct (cumulantFromMoment m) π := by
  classical
  exact (moebius_inversion_bot (partitionProduct (cumulantFromMoment m)) (partitionProduct m)
    (fun σ => (sum_Iic_partitionProduct_cumulantFromMoment m σ).symm) π).symm

/-- The ordinary Möbius formula is the unit-weight specialization of the recursive inverse,
including its zero value on empty support. -/
theorem weightedCumulantFromMoment_one (m : Finset α → R) :
    weightedCumulantFromMoment (fun _ _ => 1) m = cumulantFromMoment m := by
  funext S
  exact weightedCumulantFromMoment_eq_of_moment_eq (fun _ _ => 1) m
    (cumulantFromMoment m) S (fun _ _ _ => rfl) (cumulantFromMoment_empty m)
    (fun _ _ hT => (momentFromCumulant_cumulantFromMoment m hT).symm)

/-- Zero-empty cumulant coordinates and unit-empty moment coordinates are equivalent. -/
noncomputable def momentCumulantEquiv :
    {f : Finset α → R // f ∅ = 0} ≃ {f : Finset α → R // f ∅ = 1} where
  toFun κ := ⟨momentFromCumulant κ.val, momentFromCumulant_empty κ.val⟩
  invFun m := ⟨cumulantFromMoment m.val, cumulantFromMoment_empty m.val⟩
  left_inv κ := by
    apply Subtype.ext
    funext S
    change cumulantFromMoment (momentFromCumulant κ.val) S = κ.val S
    by_cases hS : S = ∅
    · subst S
      rw [cumulantFromMoment_empty, κ.property]
    · exact cumulantFromMoment_momentFromCumulant κ.val hS
  right_inv m := by
    apply Subtype.ext
    funext S
    change momentFromCumulant (cumulantFromMoment m.val) S = m.val S
    by_cases hS : S = ∅
    · subst S
      rw [momentFromCumulant_empty, m.property]
    · exact momentFromCumulant_cumulantFromMoment m.val hS

/-- A moment decomposition determines its classical cumulants on every support once the
empty cumulant is fixed to zero. -/
theorem cumulantFromMoment_eq_of_moment_eq {m κ : Finset α → R} (hκ : κ ∅ = 0)
    (hm : ∀ S, m S = momentFromCumulant κ S) :
    cumulantFromMoment m = κ := by
  rw [funext hm]
  exact congrArg Subtype.val (momentCumulantEquiv.symm_apply_apply ⟨κ, hκ⟩)

end Finpartition

namespace Combinatorics.ConnectedDecomposition

attribute [local instance] fintypeObject fintypeConnectedObject

/-- Möbius inversion extracts the connected sums of a componentwise product. -/
theorem cumulantFromMoment_sum_eq_sum_connected (D : ConnectedDecomposition α)
    (w : ∀ {T : Finset α}, D.Object T → R)
    (c : ∀ {T : Finset α}, D.ConnectedObject T → R)
    (h : ∀ {T : Finset α} (d : D.Object T),
      w d = ∏ B : (D.decompose T d).1.parts, c ((D.decompose T d).2 B)) :
    Finpartition.cumulantFromMoment (fun T => ∑ d : D.Object T, w d) =
      fun T => ∑ d : D.ConnectedObject T, c d := by
  apply Finpartition.cumulantFromMoment_eq_of_moment_eq
  · letI := D.connectedObject_empty
    simp
  · exact fun T => D.sum_eq_momentFromCumulant T w c h

end Combinatorics.ConnectedDecomposition
