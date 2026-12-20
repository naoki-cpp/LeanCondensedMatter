import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

set_option linter.style.header false

/-!
# Signs of ordered exterior source monomials

Products of increasing exterior basis monomials use the right-before-left
inversions of the source labels. This calibrates Mathlib's sorting permutation
to the same convention used in fermionic Wick partition shuffles. Repeated
sources give zero; no Grassmann integration or state is involved.
-/

open scoped BigOperators

namespace Combinatorics

open Set.powersetCard

variable {I : Type*} [LinearOrder I] {m n : ℕ}

private theorem sum_orderIsoOfFin {M : Type*} [AddCommMonoid M]
    (s : Set.powersetCard I m) (f : I → M) :
    (∑ i : Fin m, f (orderIsoOfFin s i)) = ∑ x ∈ s.val, f x :=
  ((orderIsoOfFin s).toEquiv.sum_comp (fun x => f x.val)).trans
    (Finset.sum_subtype s.val (fun _ => Iff.rfl) f).symm

/-- The permutation that sorts two disjoint increasing source blocks has
one negative sign for each second-block label preceding a first-block label. -/
theorem sign_permOfDisjoint_eq_pow_crossInversions
    (s : Set.powersetCard I m) (t : Set.powersetCard I n) (h : Disjoint s.val t.val) :
    (permOfDisjoint h).sign =
      (-1 : ℤˣ) ^ (∑ x ∈ s.val, ∑ y ∈ t.val, if y < x then 1 else 0) := by
  let order := orderIsoOfFin (disjUnion h)
  let joined := ((orderIsoOfFin s).toEquiv.sumCongr (orderIsoOfFin t).toEquiv).trans
    (Equiv.Finset.disjUnionEquiv s.val t.val h)
  let sorted := joined.trans order.symm.toEquiv
  have hsort (x : Fin m ⊕ Fin n) : (order (sorted x) : I) = (joined x : I) :=
    congrArg Subtype.val (order.apply_symm_apply (joined x))
  have hL (i : Fin m) : (order (sorted (Sum.inl i)) : I) = (orderIsoOfFin s i : I) := by
    rw [hsort]
    simp [joined]
  have hR (j : Fin n) : (order (sorted (Sum.inr j)) : I) = (orderIsoOfFin t j : I) := by
    rw [hsort]
    simp [joined]
  have hleft : StrictMono (fun i : Fin m => sorted (Sum.inl i)) := by
    intro i j hij
    apply order.lt_iff_lt.mp
    change (order (sorted (Sum.inl i)) : I) < (order (sorted (Sum.inl j)) : I)
    rw [hL, hL]
    exact (orderIsoOfFin s).strictMono hij
  have hright : StrictMono (fun i : Fin n => sorted (Sum.inr i)) := by
    intro i j hij
    apply order.lt_iff_lt.mp
    change (order (sorted (Sum.inr i)) : I) < (order (sorted (Sum.inr j)) : I)
    rw [hR, hR]
    exact (orderIsoOfFin t).strictMono hij
  have hsorted (i : Fin m) (j : Fin n) :
      sorted (Sum.inr j) < sorted (Sum.inl i) ↔
        ((orderIsoOfFin t) j : I) < ((orderIsoOfFin s) i : I) := by
    rw [← order.lt_iff_lt]
    change (order (sorted (Sum.inr j)) : I) < (order (sorted (Sum.inl i)) : I) ↔ _
    rw [hR, hL]
  have fixedL : StrictMono (fun i : Fin m => (finSumFinEquiv (Sum.inl i) : Fin (m+n))) := by
    intro i j hij
    simpa only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hij
  have fixedR : StrictMono (fun j : Fin n => (finSumFinEquiv (Sum.inr j) : Fin (m+n))) := by
    intro i j hij
    simp only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] at *
    omega
  have hz (i : Fin m) (j : Fin n) :
      ¬ (finSumFinEquiv (Sum.inr j) : Fin (m+n)) < finSumFinEquiv (Sum.inl i) := by
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
      Fin.val_castAdd, Fin.val_natAdd]
    omega
  change Equiv.Perm.sign (finSumFinEquiv.symm.trans sorted) = _
  have hsign : Equiv.Perm.sign (finSumFinEquiv.symm.trans sorted) =
      (-1 : ℤˣ) ^ (∑ i : Fin m, ∑ j : Fin n,
        if (orderIsoOfFin t j : I) < (orderIsoOfFin s i : I) then 1 else 0) := by
    simpa only [hz, hsorted, ite_false, Finset.sum_const_zero, zero_add] using
      sign_relative_binarySplittings_eq_inversionCounts finSumFinEquiv sorted fixedL fixedR hleft hright
  rw [hsign]
  congr 1
  calc
    _ = ∑ i : Fin m, ∑ y ∈ t.val, if y < (orderIsoOfFin s i : I) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ =>
        sum_orderIsoOfFin t (fun y => if y < (orderIsoOfFin s i : I) then 1 else 0)
    _ = _ := sum_orderIsoOfFin s fun x => ∑ y ∈ t.val, if y < x then 1 else 0

end Combinatorics

namespace ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder I]

/-- The Grassmann product of two increasing source monomials. For disjoint
supports, the sign counts inversions of the concatenated sources; for
overlapping supports the product vanishes. -/
theorem basis_mul_eq_signed_union (b : Module.Basis I R V) (s t : Finset I) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      if Disjoint s t then
        ((-1 : ℤˣ) ^ (∑ x ∈ s, ∑ y ∈ t, if y < x then 1 else 0)) •
          b.ExteriorAlgebra (s ∪ t)
      else 0 := by
  let S := Set.powersetCard.ofCard (show s.card = s.card from rfl)
  let T := Set.powersetCard.ofCard (show t.card = t.card from rfl)
  by_cases h : Disjoint s t
  · rw [ite_eq_left h]
    calc
      _ = (Set.powersetCard.permOfDisjoint h).sign • b.ExteriorAlgebra (s.disjUnion t h) :=
        basis_mul_of_disjoint b S T h
      _ = _ := by
        rw [Combinatorics.sign_permOfDisjoint_eq_pow_crossInversions S T h,
          Finset.disjUnion_eq_union]
        rfl
  · rw [ite_eq_right h]
    exact basis_mul_of_not_disjoint b S T h

/-! The increasing two-source word and all three four-source matchings. -/

example (b : Module.Basis (Fin 2) R V) :
    b.ExteriorAlgebra ({0} : Finset (Fin 2)) * b.ExteriorAlgebra ({1} : Finset (Fin 2)) =
      b.ExteriorAlgebra (Finset.univ : Finset (Fin 2)) := by
  have hd : Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by decide
  have hc : (∑ x ∈ ({0} : Finset (Fin 2)), ∑ y ∈ ({1} : Finset (Fin 2)),
      if y < x then 1 else 0) = 0 := by decide
  have hu : ({0} : Finset (Fin 2)) ∪ ({1} : Finset (Fin 2)) = (Finset.univ : Finset (Fin 2)) := by decide
  rw [basis_mul_eq_signed_union, ite_eq_left hd, hc, hu]
  norm_num

private theorem separatedFourSources (b : Module.Basis (Fin 4) R V) :
    b.ExteriorAlgebra ({0, 1} : Finset (Fin 4)) * b.ExteriorAlgebra ({2, 3} : Finset (Fin 4)) =
      b.ExteriorAlgebra (Finset.univ : Finset (Fin 4)) := by
  have hd : Disjoint ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by decide
  have hc : (∑ x ∈ ({0, 1} : Finset (Fin 4)), ∑ y ∈ ({2, 3} : Finset (Fin 4)),
      if y < x then 1 else 0) = 0 := by decide
  have hu : ({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)) := by decide
  rw [basis_mul_eq_signed_union, ite_eq_left hd, hc, hu]
  norm_num

private theorem crossedFourSources (b : Module.Basis (Fin 4) R V) :
    b.ExteriorAlgebra ({0, 2} : Finset (Fin 4)) * b.ExteriorAlgebra ({1, 3} : Finset (Fin 4)) =
      -b.ExteriorAlgebra (Finset.univ : Finset (Fin 4)) := by
  have hd : Disjoint ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) := by decide
  have hc : (∑ x ∈ ({0, 2} : Finset (Fin 4)), ∑ y ∈ ({1, 3} : Finset (Fin 4)),
      if y < x then 1 else 0) = 1 := by decide
  have hu : ({0, 2} : Finset (Fin 4)) ∪ ({1, 3} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)) := by decide
  rw [basis_mul_eq_signed_union, ite_eq_left hd, hc, hu]
  simp [Units.smul_def]

private theorem nestedFourSources (b : Module.Basis (Fin 4) R V) :
    b.ExteriorAlgebra ({0, 3} : Finset (Fin 4)) * b.ExteriorAlgebra ({1, 2} : Finset (Fin 4)) =
      b.ExteriorAlgebra (Finset.univ : Finset (Fin 4)) := by
  have hd : Disjoint ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 4)) := by decide
  have hc : (∑ x ∈ ({0, 3} : Finset (Fin 4)), ∑ y ∈ ({1, 2} : Finset (Fin 4)),
      if y < x then 1 else 0) = 2 := by decide
  have hu : ({0, 3} : Finset (Fin 4)) ∪ ({1, 2} : Finset (Fin 4)) = (Finset.univ : Finset (Fin 4)) := by decide
  rw [basis_mul_eq_signed_union, ite_eq_left hd, hc, hu]
  norm_num

/-- Four-source regression: subtracting the three signed pair products has the
`−,+,−` pattern in the increasing full-support coefficient. -/
example (b : Module.Basis (Fin 4) R V) (a01 a02 a03 a12 a13 a23 a0123 : R) :
    a0123 • b.ExteriorAlgebra Finset.univ -
      ((a01 * a23) • (b.ExteriorAlgebra {0, 1} * b.ExteriorAlgebra {2, 3}) +
        (a02 * a13) • (b.ExteriorAlgebra {0, 2} * b.ExteriorAlgebra {1, 3}) +
        (a03 * a12) • (b.ExteriorAlgebra {0, 3} * b.ExteriorAlgebra {1, 2})) =
      (a0123 - a01 * a23 + a02 * a13 - a03 * a12) • b.ExteriorAlgebra Finset.univ := by
  rw [separatedFourSources, crossedFourSources, nestedFourSources]
  simp only [sub_smul, add_smul, smul_neg]
  abel

end ExteriorAlgebra

namespace Finpartition

/-- For an explicitly ordered two-block partition, the two exterior basis factors
give exactly the partition's ordered Koszul sign. Thus for two even blocks the
existing order-independence theorem applies directly to the exterior product. -/
theorem exteriorBasis_mul_of_two_parts
    {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder I]
    (b : Module.Basis I R V) {S : Finset I} (π : Finpartition S)
    (A B : π.parts) (hparts : ∀ C : π.parts, C = A ∨ C = B)
    (order : π.parts ≃ Fin (Fintype.card π.parts)) (hab : order A < order B) :
    b.ExteriorAlgebra A.val * b.ExteriorAlgebra B.val =
      ((-1 : ℤˣ) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount order) •
        b.ExteriorAlgebra S := by
  classical
  have hne : A ≠ B := fun h => hab.ne (congrArg order h)
  have hd : Disjoint A.val B.val :=
    π.disjoint A.property B.property (fun h => hne (Subtype.ext h))
  have hu : A.val ∪ B.val = S := by
    apply Finset.Subset.antisymm (Finset.union_subset (π.le A.property) (π.le B.property))
    intro x hx
    have hm := π.mem_part_self.2 hx
    rcases hparts ⟨π.part x, π.part_mem.2 hx⟩ with h | h
    · exact Finset.mem_union_left _ (congrArg Subtype.val h ▸ hm)
    · exact Finset.mem_union_right _ (congrArg Subtype.val h ▸ hm)
  have hoff : (Finset.univ : Finset π.parts).offDiag = {(A, B), (B, A)} := by
    ext ⟨C,D⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    rcases hparts C with rfl | rfl <;> rcases hparts D with rfl | rfl <;> simp [hne, hne.symm]
  rw [ExteriorAlgebra.basis_mul_eq_signed_union, ite_eq_left hd, hu]
  congr 2
  unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
  rw [hoff, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  simp only [hab, not_lt_of_gt hab, ite_true, ite_false, add_zero]
  exact (shuffleOfIncreasingOrder_blockInversionCount S π A B hne).symm

end Finpartition
