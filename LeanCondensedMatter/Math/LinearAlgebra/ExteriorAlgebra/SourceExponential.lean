import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.RingTheory.Nilpotent.Exp

set_option linter.style.header false

/-!
# Finite exterior source exponentials

An even source polynomial without a constant term is a sum of commuting,
square-zero basis terms. Expanding the nilpotent exponential leaves exactly
the products on partitions of the coefficient's support.
-/

open scoped BigOperators
open Function

private theorem exp_sum_squareZero {A ι : Type*} [Ring A] [Module ℚ A]
    (s : Finset ι) (f : ι → A) (hc : ∀ i j, Commute (f i) (f j))
    (hz : ∀ i, f i ^ 2 = 0) :
    IsNilpotent (∑ i ∈ s, f i) ∧
      IsNilpotent.exp (∑ i ∈ s, f i) =
        ∑ t ∈ s.powerset, t.noncommProd f (fun i _ j _ _ => hc i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, IsNilpotent.exp_zero,
        Finset.powerset_empty, Finset.sum_singleton]
      exact ⟨⟨1, pow_one (0 : A)⟩, (Finset.noncommProd_empty f _).symm⟩
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_powerset_insert hi]
      have hcs := Commute.sum_right s f (f i) fun j _ => hc i j
      have hexp : IsNilpotent.exp (f i) = 1 + f i := by
        rw [IsNilpotent.exp_eq_sum (hz i)]
        simp [Finset.sum_range_succ, Nat.factorial]
      refine ⟨hcs.isNilpotent_add ⟨2, hz i⟩ ih.1, ?_⟩
      rw [IsNilpotent.exp_add_of_commute hcs ⟨2, hz i⟩ ih.1, hexp, ih.2,
        add_mul, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun t ht =>
        (Finset.noncommProd_insert_of_notMem t i f _
          (fun h => hi (Finset.mem_powerset.mp ht h))).symm

namespace ExteriorAlgebra

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder I]

/-- Weighted exterior source monomials commute if all odd coefficients vanish. -/
theorem sourceTerm_commute (b : Module.Basis I R V) (c : Finset I → R)
    (hodd : ∀ T, ¬ Even T.card → c T = 0) (S T : Finset I) :
    Commute (c S • b.ExteriorAlgebra S) (c T • b.ExteriorAlgebra T) := by
  by_cases hS : Even S.card
  · by_cases hT : Even T.card
    · change _ * _ = _ * _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c S), basis_apply, basis_apply b T]
      unfold ιMulti_family
      rw [ιMulti_mul_ιMulti_anticomm, (hT.mul_right _).neg_one_pow, one_smul]
    · simp [hodd T hT]
  · simp [hodd S hS]

private theorem sourceTerm_sq_zero (b : Module.Basis I R V) (c : Finset I → R)
    (he : c ∅ = 0) (T : Finset I) : (c T • b.ExteriorAlgebra T) ^ 2 = 0 := by
  by_cases hT : T = ∅
  · simp [hT, he]
  · have h : b.ExteriorAlgebra T * b.ExteriorAlgebra T = 0 := by
      exact basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (rfl : T.card = T.card))
        (Set.powersetCard.ofCard (rfl : T.card = T.card)) (by simpa using hT)
    rw [pow_two, smul_mul_smul_comm, h, smul_zero]

private noncomputable def sourceTermProd (b : Module.Basis I R V) (c : Finset I → R)
    (hodd : ∀ T, ¬ Even T.card → c T = 0) (F : Finset (Finset I)) : ExteriorAlgebra R V :=
  F.noncommProd (fun T => c T • b.ExteriorAlgebra T)
    (fun S _ T _ _ => sourceTerm_commute b c hodd S T)

private theorem sourceTermProd_support (b : Module.Basis I R V) (c : Finset I → R)
    (hodd : ∀ T, ¬ Even T.card → c T = 0) (F : Finset (Finset I)) :
    ∃ k : R, sourceTermProd b c hodd F = k • b.ExteriorAlgebra (F.sup id) ∧
      (¬ (F : Set (Finset I)).PairwiseDisjoint id → k = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      refine ⟨1, ?_, by simp⟩
      have hunit : sourceTermProd b c hodd ∅ = 1 := Finset.noncommProd_empty _ _
      rw [hunit, Finset.sup_empty, Finset.bot_eq_empty, one_smul, basis_apply]
      exact (ιMulti_zero_apply _).symm
  | insert T F hT ih =>
      obtain ⟨k, hk, hk0⟩ := ih
      have hprod : sourceTermProd b c hodd (insert T F) =
          (c T • b.ExteriorAlgebra T) * sourceTermProd b c hodd F :=
        Finset.noncommProd_insert_of_notMem F T _ _ hT
      rw [hprod, hk, Finset.sup_insert, smul_mul_smul_comm]
      by_cases hd : Disjoint T (F.sup id)
      · by_cases hF : (F : Set (Finset I)).PairwiseDisjoint id
        · let S := F.sup id
          let TL := Set.powersetCard.ofCard (rfl : T.card = T.card)
          let SL := Set.powersetCard.ofCard (rfl : S.card = S.card)
          let q := (Set.powersetCard.permOfDisjoint (s := TL) (t := SL) hd).sign
          have hm : b.ExteriorAlgebra T * b.ExteriorAlgebra S =
              q • b.ExteriorAlgebra (T ∪ S) := by
            have h := basis_mul_of_disjoint b TL SL hd
            change b.ExteriorAlgebra T * b.ExteriorAlgebra S =
              q • b.ExteriorAlgebra (T.disjUnion S hd) at h
            rwa [Finset.disjUnion_eq_union] at h
          refine ⟨c T * k * (↑q : ℤ), ?_, ?_⟩
          · change (c T * k) • (b.ExteriorAlgebra T * b.ExteriorAlgebra S) =
                _ • b.ExteriorAlgebra (T ∪ S)
            rw [hm, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm _ ((↑q : ℤ) : R)]
          · intro hn
            exact (hn (by
              rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
              exact ⟨hF, fun U hU _ => Finset.disjoint_sup_right.mp hd hU⟩)).elim
        · exact ⟨0, by simp [hk0 hF], fun _ => rfl⟩
      · have h : b.ExteriorAlgebra T * b.ExteriorAlgebra (F.sup id) = 0 :=
          basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (rfl : T.card = T.card))
            (Set.powersetCard.ofCard (rfl : (F.sup id).card = (F.sup id).card)) hd
        exact ⟨0, by simp [h], fun _ => rfl⟩

variable [Module ℚ (ExteriorAlgebra R V)] [Fintype I]

/-- A finite exterior source polynomial with zero empty and odd coefficients is nilpotent. -/
theorem isNilpotent_sum_sourceTerms (b : Module.Basis I R V) (c : Finset I → R)
    (he : c ∅ = 0) (hodd : ∀ T, ¬ Even T.card → c T = 0) :
    IsNilpotent (∑ T, c T • b.ExteriorAlgebra T) :=
  (exp_sum_squareZero Finset.univ _ (sourceTerm_commute b c hodd)
    (sourceTerm_sq_zero b c he)).1

/-- In degree support `S`, the nilpotent exponential of an even source
polynomial is a sum over partitions of `S`. The products may use any block
order because all nonzero source terms have even degree. -/
theorem repr_exp_sum_sourceTerms (b : Module.Basis I R V) (c : Finset I → R)
    (he : c ∅ = 0) (hodd : ∀ T, ¬ Even T.card → c T = 0) (S : Finset I) :
    b.ExteriorAlgebra.repr (IsNilpotent.exp (∑ T, c T • b.ExteriorAlgebra T)) S =
      b.ExteriorAlgebra.repr
        (∑ π : Finpartition S, (List.ofFn fun i =>
          c ((Fintype.equivFin π.parts).symm i).val •
            b.ExteriorAlgebra ((Fintype.equivFin π.parts).symm i).val).prod) S := by
  classical
  let P := sourceTermProd b c hodd
  let good (F : Finset (Finset I)) :=
    (F : Set (Finset I)).PairwiseDisjoint id ∧ F.sup id = S ∧ ∅ ∉ F
  have hs := (exp_sum_squareZero (Finset.univ : Finset (Finset I))
    (fun T => c T • b.ExteriorAlgebra T) (sourceTerm_commute b c hodd)
    (sourceTerm_sq_zero b c he)).2
  change _ = ∑ F ∈ (Finset.univ : Finset (Finset I)).powerset, P F at hs
  let coeff : ExteriorAlgebra R V →ₗ[R] R :=
    (Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap
  change coeff _ = coeff _
  simp only [hs, map_sum]
  have hg : ∀ F, coeff (P F) ≠ 0 → good F := by
    intro F hn
    obtain ⟨k, hk, hk0⟩ := sourceTermProd_support b c hodd F
    change P F = _ at hk
    change b.ExteriorAlgebra.repr (P F) S ≠ 0 at hn
    refine ⟨?_, ?_, ?_⟩
    · by_contra hF
      apply hn
      rw [hk, hk0 hF, zero_smul, map_zero, Finsupp.zero_apply]
    · by_contra hF
      apply hn
      rw [hk, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (fun h => hF h.symm), smul_zero]
    · intro hF
      apply hn
      have he' : (c ∅ • b.ExteriorAlgebra (∅ : Finset I)) *
          P (F.erase ∅) = P F := Finset.mul_noncommProd_erase F hF _ _
      rw [← he', he, zero_smul, zero_mul, map_zero, Finsupp.zero_apply]
  rw [← Finset.sum_filter_of_ne (p := good) (fun F _ => hg F)]
  let part (F : Finset (Finset I)) (h : good F) : Finpartition S :=
    ⟨F, Finset.supIndep_iff_pairwiseDisjoint.mpr h.1, h.2.1, h.2.2⟩
  refine Finset.sum_bij (fun F h => part F (Finset.mem_filter.mp h).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro F hF G hG h
    exact congrArg Finpartition.parts h
  · intro π _
    refine ⟨π.parts, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      π.disjoint, π.sup_parts, π.empty_notMem_parts⟩, ?_⟩
    exact Finpartition.ext rfl
  · intro F hF
    let π := part F (Finset.mem_filter.mp hF).2
    apply congrArg coeff
    let f := fun i => ((Fintype.equivFin π.parts).symm i).val
    let l := List.ofFn f
    have hl : l.toFinset = F := by
      ext T
      simp only [List.mem_toFinset, List.mem_ofFn, l]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((Fintype.equivFin π.parts).symm i).property
      · intro hT
        exact ⟨Fintype.equivFin π.parts ⟨T, hT⟩, by simp [f]⟩
    have hn : l.Nodup := List.nodup_ofFn.mpr (Subtype.val_injective.comp
      (Fintype.equivFin π.parts).symm.injective)
    have hp : P l.toFinset =
        (l.map fun T => c T • b.ExteriorAlgebra T).prod :=
      Finset.noncommProd_toFinset l _ _ hn
    rw [hl, List.map_ofFn] at hp
    exact hp

end ExteriorAlgebra
