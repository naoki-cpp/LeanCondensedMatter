import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

set_option linter.style.header false

/-!
# Signs of ordered exterior source monomials

Products of increasing exterior basis monomials use the right-before-left
inversions of the source labels. This calibrates Mathlib's sorting permutation
to the same convention used in fermionic Wick partition shuffles. Ordered
products over any number of partition blocks use that same sign. Repeated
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

open Combinatorics

/-- The ordered product of increasing source monomials on all blocks of
a partition is the full-support basis monomial with the existing Koszul sign.
The order is explicit: odd-sized blocks need not commute. -/
theorem exteriorBasis_orderedProd
    {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder I]
    (b : Module.Basis I R V) {S : Finset I} (π : Finpartition S)
    (order : π.parts ≃ Fin (Fintype.card π.parts)) :
    (List.ofFn fun i => b.ExteriorAlgebra (order.symm i).val).prod =
      ((-1 : ℤˣ) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount order) •
        b.ExteriorAlgebra S := by
  classical
  let size := fun B : π.parts => B.val.card
  have hsize : (∑ i, size (order.symm i)) = S.card := by
    rw [Equiv.sum_comp]
    exact (Finset.sum_subtype π.parts (fun _ => Iff.rfl) Finset.card).symm.trans π.sum_card_parts
  let slots := FiniteIndex.dependentBlockOrderIso (size ∘ order.symm) hsize
  let grouped := FamilySlotShuffleTo.ofBlockOrder size order.symm slots
  let ord := S.orderIsoOfFin (show S.card = S.card from rfl)
  let sh := π.shuffleOfIncreasingOrder
  let po := π.inducedPartOrders ord.toEquiv
  have hassm : π.assembleOrder po sh = ord.toEquiv :=
    (π.orderDecompositionEquiv).symm_apply_apply ord.toEquiv
  have hmem (B : π.parts) (j : Fin (size B)) :
      (ord (sh.slotEquiv ⟨B, j⟩) : I) ∈ B.val := by
    have h := π.assembleOrder_apply_slot po sh B j
    rw [hassm] at h
    rw [show (ord (sh.slotEquiv ⟨B, j⟩) : I) = (po B j : I) from congrArg Subtype.val h]
    exact (po B j).property
  have hlocal (B : π.parts) (j : Fin (size B)) :
      (ord (sh.slotEquiv ⟨B, j⟩) : I) =
        (B.val.orderIsoOfFin rfl j : I) := by
    apply congrFun (Finset.orderEmbOfFin_unique
      (s := B.val) (show B.val.card = size B from rfl)
      (f := fun j : Fin (size B) => (ord (sh.slotEquiv ⟨B, j⟩) : I))
      (hmem B) ?_) j
    intro i j hij
    exact Subtype.coe_lt_coe.mpr (ord.strictMono (sh.strictMono B hij))
  have hb (T : Finset I) : b.ExteriorAlgebra T =
      (List.ofFn (fun i : Fin T.card => ExteriorAlgebra.ι R (b (T.orderIsoOfFin rfl i : I)))).prod := by
    rw [ExteriorAlgebra.basis_apply]
    rfl
  let perm := grouped.ambientRelabel sh
  have hperm (k : Fin S.card) :
      perm k = sh.slotEquiv
        (VertexDiagram.orderedLegEquiv (Leg := Fin) size order.symm (ofLex (slots k))) := by
    simp [perm, grouped, FamilySlotShuffleTo.ambientRelabel, FamilySlotShuffleTo.ofBlockOrder]
    rfl
  have hgzero : grouped.orderedBlockInversionCount order = 0 := by
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    refine Finset.sum_eq_zero fun ij hij => ?_
    by_cases hlt : order ij.1 < order ij.2
    · rw [ite_eq_left hlt, grouped.blockInversionCount_of_ne (Finset.mem_offDiag.mp hij).2.2]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      apply ite_eq_right
      intro h
      exact not_lt_of_gt hlt ((FamilySlotShuffleTo.ofBlockOrder_lt_iff size order.symm slots ij.2 ij.1
        (Finset.mem_offDiag.mp hij).2.2.symm q p).mp h)
    · rw [ite_eq_right hlt]
  have hsign : Equiv.Perm.sign perm =
      (-1 : ℤˣ) ^ sh.orderedBlockInversionCount order := by
    rw [FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add grouped sh order,
      hgzero, zero_add]
  calc
    _ = (List.ofFn (fun i => (List.ofFn fun j : Fin (size (order.symm i)) =>
          ExteriorAlgebra.ι R (b ((order.symm i).val.orderIsoOfFin rfl j : I))).prod)).prod := by
      simp only [hb]
      rfl
    _ = (List.ofFn (fun k =>
          ExteriorAlgebra.ι R (b (ord (perm k) : I)))).prod := by
      rw [← FiniteIndex.prod_ofFn_dependentBlockOrderIso slots]
      congr 1
      congr 1
      funext k
      rw [hperm, hlocal]
      rfl
    _ = _ := by
      change ExteriorAlgebra.ιMulti R S.card ((fun k => b (ord k : I)) ∘ perm) = _
      rw [AlternatingMap.map_perm, hsign, hb]
      rfl


private theorem exteriorProd_map_smul {A R : Type*} [CommRing R] [Ring A] [Algebra R A]
    (l : List (R × A)) :
    (l.map fun x => x.1 • x.2).prod = (l.map Prod.fst).prod • (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- A scalar coefficient on each partition block contributes its ordinary product; the
only additional sign comes from ordering the exterior monomials. -/
theorem exteriorBasis_orderedProd_smul
    {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder I]
    (b : Module.Basis I R V) {S : Finset I} (π : Finpartition S)
    (order : π.parts ≃ Fin (Fintype.card π.parts)) (c : Finset I → R) :
    (List.ofFn fun i => c (order.symm i).val • b.ExteriorAlgebra (order.symm i).val).prod =
      ((-1 : R) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount order *
        ∏ B : π.parts, c B.val) • b.ExteriorAlgebra S := by
  have h := exteriorProd_map_smul
    (List.ofFn fun i => (c (order.symm i).val, b.ExteriorAlgebra (order.symm i).val))
  simp only [List.map_ofFn, Function.comp_def] at h
  rw [h, List.prod_ofFn, Equiv.prod_comp order.symm (fun B : π.parts => c B.val),
    exteriorBasis_orderedProd b π order]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul]
  simp [mul_comm]

end Finpartition
