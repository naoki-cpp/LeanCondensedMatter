import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Order.Partition.Finpartition
import Mathlib.Geometry.Group.WordMetric

set_option linter.style.header false

/-!
# Orbit partitions and reflection length

A permutation of a finite type partitions it into orbits via Mathlib's
`Equiv.Perm.SameCycle.setoid` and `Finpartition.ofSetoid`.
The generating family of all transpositions uses `Group.Generators.ofSet`,
and its Mathlib word length is identified with both the cycle-type excess
and the sum of orbit-block excesses. Fixed points contribute zero.
Mathlib's `Perm.partition` records the integer partition including fixed points, whereas
`orbitFinpartition` records the actual subsets of the underlying label set. The latter is needed
for blockwise connected contributions. The reflection-length lower bound uses the standard fact
that a transposition changes the number of cycles by at most one (only the merging bound is needed).

The decidability of `SameCycle` is taken as an instance argument by the structural partition API.
The cycle-factor comparison uses Mathlib's canonical decidability instance supplied by the finite
index type.
-/

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- On a nontrivial finite type, a permutation is a single orbit on the whole type
exactly when its cycle type is the singleton containing the ambient cardinality. -/
theorem isCycleOn_univ_iff_cycleType_eq_singleton_card [Nontrivial α] (σ : Perm α) :
    σ.IsCycleOn (_root_.Set.univ : _root_.Set α) ↔ σ.cycleType = {Fintype.card α} := by
  have huniv : (_root_.Set.univ : _root_.Set α).Nontrivial := _root_.Set.nontrivial_univ
  constructor
  · intro hσ
    have hcycle : σ.IsCycle := by
      rw [Equiv.Perm.isCycle_iff_exists_isCycleOn]
      exact ⟨_root_.Set.univ, huniv, hσ, by simp⟩
    have hsupp : σ.support = (Finset.univ : Finset α) := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      exact Equiv.Perm.mem_support.mpr (hσ.apply_ne huniv (by simp))
    rw [hcycle.cycleType, hsupp, Finset.card_univ]
  · intro htype
    have hcycle : σ.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by simp [htype])
    have hcard : σ.support.card = Fintype.card α := by
      rw [← σ.sum_cycleType, htype]
      simp
    have hsupp : σ.support = (Finset.univ : Finset α) :=
      (Finset.card_eq_iff_eq_univ σ.support).1 hcard
    have hset : {x : α | σ x ≠ x} = _root_.Set.univ := by
      ext x
      simp [← Equiv.Perm.mem_support, hsupp]
    rw [← hset]
    exact hcycle.isCycleOn

end Equiv.Perm

namespace Combinatorics

open Equiv Equiv.Perm Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The partition of a finite type into the orbits of a permutation. -/
def orbitFinpartition (σ : Perm α) [DecidableRel σ.SameCycle] :
    Finpartition (univ : Finset α) :=
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

private theorem cycleType_card_le_sum (σ : Perm α) :
    σ.cycleType.card ≤ σ.cycleType.sum := by
  simpa using (Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := (1 : ℕ))
    (fun _ hn => Nat.le_of_lt (Equiv.Perm.one_lt_of_mem_cycleType hn)))

/-- Two points lie in the same block exactly when they are in the same permutation orbit. -/
theorem mem_part_orbitFinpartition_iff (σ : Perm α) [DecidableRel σ.SameCycle] (a b : α) :
    b ∈ (orbitFinpartition σ).part a ↔ σ.SameCycle a b :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem support_cycleOf_eq_orbitPart (σ : Perm α)
    (x : α) (hx : x ∈ σ.support) :
    (σ.cycleOf x).support = (orbitFinpartition σ).part x := by
  ext y
  rw [Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hx),
    mem_part_orbitFinpartition_iff]

private theorem cycleType_sub_eq_sum_orbitFinpartition (σ : Perm α) :
    (σ.cycleType.sum : ℤ) - σ.cycleType.card =
      ∑ B ∈ (orbitFinpartition σ).parts, ((B.card : ℤ) - 1) := by
  classical
  let P := orbitFinpartition σ
  have hsupport (c : Perm α) (hc : c ∈ σ.cycleFactorsFinset) (x : α)
      (hx : x ∈ c.support) : c.support = P.part x := by
    rw [Equiv.Perm.cycle_is_cycleOf hx hc]
    exact support_cycleOf_eq_orbitPart σ x
      (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx)
  calc
    (σ.cycleType.sum : ℤ) - σ.cycleType.card =
        ∑ c ∈ σ.cycleFactorsFinset, ((c.support.card : ℤ) - 1) := by
      simp [Equiv.Perm.cycleType_def, Finset.sum_sub_distrib]
    _ =
        ∑ B ∈ P.parts.filter (fun B => 1 < B.card), ((B.card : ℤ) - 1) := by
      refine Finset.sum_bij (fun c _ => c.support) ?_ ?_ ?_ ?_
      · intro c hc
        have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hcycle.nonempty_support
        exact Finset.mem_filter.mpr ⟨by
          rw [hsupport c hc x hx]
          exact P.part_mem.mpr (by simp), hcycle.two_le_card_support⟩
      · intro c hc d hd he
        obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        exact (Equiv.Perm.cycle_is_cycleOf hx hc).trans
          (Equiv.Perm.cycle_is_cycleOf (he ▸ hx) hd).symm
      · intro B hB
        obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hB
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hmem
        have hpart := P.part_eq_of_mem hmem hx
        have hmove : x ∈ σ.support := by
          by_contra hn
          obtain ⟨y, hy, hyne⟩ := B.exists_mem_ne hcard x
          have hsame := (mem_part_orbitFinpartition_iff σ x y).mp (hpart.symm ▸ hy)
          exact hyne (hsame.eq_of_left (Equiv.Perm.notMem_support.mp hn)).symm
        refine ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hmove, ?_⟩
        exact (support_cycleOf_eq_orbitPart σ x hmove).trans hpart
      · intro c hc
        rfl
    _ = ∑ B ∈ P.parts, ((B.card : ℤ) - 1) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro B hB hn
      have hle : B.card ≤ 1 := not_lt.mp fun h => hn (Finset.mem_filter.mpr ⟨hB, h⟩)
      have heq := le_antisymm hle (Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB))
      simp [heq]

private theorem orbit_card_le (σ : Perm α) :
    (orbitFinpartition σ).parts.card ≤ Fintype.card α := by
  simpa using (orbitFinpartition σ).card_parts_le_card

private theorem cycleType_sub_eq_card_sub_card_orbitFinpartition (σ : Perm α) :
    σ.cycleType.sum - σ.cycleType.card =
      Fintype.card α - (orbitFinpartition σ).parts.card := by
  have h := cycleType_sub_eq_sum_orbitFinpartition σ
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, (orbitFinpartition σ).sum_card_parts,
    Finset.card_univ, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hc := cycleType_card_le_sum σ
  have ho := orbit_card_le σ
  omega

/-- All transpositions generate the finite symmetric group. The word length
is Mathlib's ordinary group word length, not a second project-local definition. -/
def transpositionGenerators (α : Type*) [DecidableEq α] [Fintype α] :
    Group.Generators (Perm α) {σ : Perm α // σ.IsSwap} :=
  Group.Generators.ofSet Equiv.Perm.closure_isSwap

private theorem wordLength_cycle_le (σ : Perm α) (hσ : σ.IsCycle) :
    (transpositionGenerators α).wordLength σ + 1 ≤ σ.support.card := by
  have hlist (l : List α) (hl : l.Nodup) (hne : 0 < l.length) :
      (transpositionGenerators α).wordLength l.formPerm + 1 ≤ l.length := by
    induction l with
    | nil => simp at hne
    | cons x l ih =>
        cases l with
        | nil => simp
        | cons y l =>
            have hxy : x ≠ y := fun h => hl.notMem (by simp [h])
            have hs : (transpositionGenerators α).wordLength (Equiv.swap x y) ≤ 1 := by
              apply ((transpositionGenerators α).wordLength_le_iff _).mpr
              exact ⟨[(⟨Equiv.swap x y, ⟨x, y, hxy, rfl⟩⟩, true)],
                le_rfl, by simp [transpositionGenerators]⟩
            rw [List.formPerm_cons_cons]
            have hmul := (transpositionGenerators α).wordLength_mul_le
              (Equiv.swap x y) (y :: l).formPerm
            have ht := ih hl.of_cons (by simp)
            simp only [List.length_cons] at ht ⊢
            omega
  obtain ⟨x, hx⟩ := hσ.nonempty_support
  have hlen := Equiv.Perm.length_toList_pos_of_mem_support σ x hx
  simpa only [Equiv.Perm.formPerm_toList, Equiv.Perm.length_toList,
    hσ.cycleOf_eq (Equiv.Perm.mem_support.mp hx)] using hlist (σ.toList x) (σ.nodup_toList x) hlen

private theorem wordLength_le_cycleType_sub (σ : Perm α) :
    (transpositionGenerators α).wordLength σ ≤ σ.cycleType.sum - σ.cycleType.card := by
  apply (Nat.le_sub_iff_add_le (cycleType_card_le_sum σ)).mpr
  refine Equiv.Perm.cycle_induction_on
    (fun τ => (transpositionGenerators α).wordLength τ + τ.cycleType.card ≤ τ.cycleType.sum)
    σ ?_ ?_ ?_
  · simp
  · intro τ hτ
    simpa [hτ.cycleType] using wordLength_cycle_le τ hτ
  · intro τ υ hdis _ hτ hυ
    have hsum := (transpositionGenerators α).wordLength_mul_le τ υ
    simp only [hdis.cycleType_mul, Multiset.sum_add, Multiset.card_add]
    omega

/-- Multiplication by a transposition can merge at most two old orbit blocks.
The merged-block label is constant on the new orbits. Representatives of those
orbits therefore surject onto the old blocks other than the second endpoint's block. -/
private theorem cycleType_sub_swap_mul_le (σ : Perm α) (a b : α) :
    (Equiv.swap a b * σ).cycleType.sum - (Equiv.swap a b * σ).cycleType.card ≤
      σ.cycleType.sum - σ.cycleType.card + 1 := by
  classical
  have _hσ := cycleType_card_le_sum σ
  have _hτ := cycleType_card_le_sum (Equiv.swap a b * σ)
  let τ : Perm α := Equiv.swap a b * σ
  let P := orbitFinpartition σ
  let Q := orbitFinpartition τ
  let label (x : α) : Finset α :=
    if P.part x = P.part b then P.part a else P.part x
  have hpart (x : α) : P.part (σ x) = P.part x := by
    apply P.part_eq_of_mem (P.part_mem.mpr (by simp))
    exact (mem_part_orbitFinpartition_iff σ x (σ x)).mpr ⟨1, by simp⟩
  have hmerge : label a = label b := by simp [label]
  have hstep (x : α) : label (τ x) = label x := by
    change label (Equiv.swap a b (σ x)) = label x
    rw [Equiv.apply_swap_eq_self hmerge]
    simp only [label, hpart]
  have hlabel {x y : α} (h : τ.SameCycle x y) : label x = label y := by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have he := Function.iterate_invariant
      (f := (τ : α → α)) (g := label) (funext hstep) n
    simpa only [Function.comp_apply, Equiv.Perm.coe_pow] using (congrFun he x).symm
  obtain ⟨R, _, hR⟩ := Q.exists_subset_part_bijOn
  have hsurj : Set.SurjOn label (↑R : Set α)
      (↑(P.parts.erase (P.part b)) : Set (Finset α)) := by
    intro B hB
    have hB' := Finset.mem_erase.mp hB
    obtain ⟨x, _, hpx⟩ := P.part_surjOn hB'.2
    obtain ⟨y, hy, hyq⟩ := hR.2.2 (Q.part_mem.mpr (by simp : x ∈ univ))
    have hs : τ.SameCycle y x := (mem_part_orbitFinpartition_iff τ y x).1 (by
      change x ∈ Q.part y
      rw [hyq]
      exact Q.mem_part_self.mpr (by simp))
    exact ⟨y, hy, (hlabel hs).trans (by simp [label, hpx, hB'.1])⟩
  have hinj : (P.parts.erase (P.part b)).card ≤ Q.parts.card :=
    (Finset.card_le_card_of_surjOn label hsurj).trans
      (Finset.card_le_card_of_injOn Q.part hR.1 hR.2.1)
  have _hp : 1 ≤ P.parts.card := Finset.card_pos.mpr ⟨P.part b, P.part_mem.mpr (by simp)⟩
  rw [Finset.card_erase_of_mem (P.part_mem.mpr (by simp))] at hinj
  have hP := P.card_parts_le_card
  have hQ := Q.card_parts_le_card
  simp only [Finset.card_univ] at hP hQ
  rw [cycleType_sub_eq_card_sub_card_orbitFinpartition,
    cycleType_sub_eq_card_sub_card_orbitFinpartition]
  change Fintype.card α - Q.parts.card ≤ Fintype.card α - P.parts.card + 1
  omega

/-- Reflection length in a finite symmetric group is the total cycle excess. -/
theorem transposition_wordLength_eq_cycleType_sub (σ : Perm α) :
    (transpositionGenerators α).wordLength σ = σ.cycleType.sum - σ.cycleType.card := by
  have _hc := cycleType_card_le_sum (α := α)
  apply le_antisymm (wordLength_le_cycleType_sub σ)
  obtain ⟨l, hl, he⟩ := (transpositionGenerators α).exists_isGeodesic σ
  subst σ
  rw [hl.eq]
  clear hl
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨⟨s, hs⟩, b⟩ := g
    obtain ⟨x, y, hxy, rfl⟩ := hs
    have h := cycleType_sub_swap_mul_le ((transpositionGenerators α).wordProd l) x y
    cases b <;> rw [Group.Generators.wordProd_cons] <;>
      exact h.trans (Nat.add_le_add_right ih 1)

/-- Reflection length is the sum of the excess sizes of the permutation orbits. -/
theorem transposition_wordLength_eq_sum_orbitFinpartition (σ : Perm α) :
    ((transpositionGenerators α).wordLength σ : ℤ) =
      ∑ B ∈ (orbitFinpartition σ).parts, ((B.card : ℤ) - 1) := by
  rw [transposition_wordLength_eq_cycleType_sub, Nat.cast_sub (cycleType_card_le_sum σ)]
  exact cycleType_sub_eq_sum_orbitFinpartition σ

/-- The reflection-length formula n - c(σ), counting singleton orbits as cycles.
See Petersen and Tenner, *The depth of a permutation*, https://arxiv.org/abs/1202.4765. -/
theorem transposition_wordLength_eq_card_sub_card_orbitFinpartition (σ : Perm α) :
    (transpositionGenerators α).wordLength σ =
      Fintype.card α - (orbitFinpartition σ).parts.card := by
  have _ho := orbit_card_le σ
  have _hc := cycleType_card_le_sum σ
  exact (transposition_wordLength_eq_cycleType_sub σ).trans
    (cycleType_sub_eq_card_sub_card_orbitFinpartition σ)

/-- The parity of the reflection length agrees with the cycle-type sign exponent. -/
theorem transposition_wordLength_mod_two (σ : Perm α) :
    (σ.cycleType.sum + σ.cycleType.card) % 2 =
      (transpositionGenerators α).wordLength σ % 2 := by
  rw [transposition_wordLength_eq_cycleType_sub]
  have h := cycleType_card_le_sum σ
  omega

end Combinatorics
