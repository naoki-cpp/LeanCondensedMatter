import Mathlib.GroupTheory.Perm.Cycle.Type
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
    have hcycle : σ.IsCycle := by
      apply (Equiv.Perm.card_cycleType_eq_one).1
      simp [htype]
    have hsingleton :
        ({σ.support.card} : Multiset ℕ) = {Fintype.card α} := by
      calc
        ({σ.support.card} : Multiset ℕ) = σ.cycleType := hcycle.cycleType.symm
        _ = {Fintype.card α} := htype
    have hcard : σ.support.card = Fintype.card α := by
      simpa using hsingleton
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
  have h : ∀ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) → s.card ≤ s.sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
        have ha : 1 ≤ a := hs a (by simp)
        have hs' : ∀ b ∈ s, 1 ≤ b := by
          intro b hb
          exact hs b (by simp [hb])
        simpa [Nat.add_comm] using Nat.add_le_add ha (ih hs')
  exact h σ.cycleType fun _ ha =>
    Nat.le_of_lt (Equiv.Perm.one_lt_of_mem_cycleType ha)

private theorem cycleType_sub_eq_sum_cycleFactorsFinset (σ : Perm α) :
    σ.cycleType.sum - σ.cycleType.card = ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1) := by
  have hsum : (∑ c ∈ σ.cycleFactorsFinset, c.support.card) = σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType σ, Equiv.Perm.cycleType_def]
    simp
  have hcard : σ.cycleType.card = σ.cycleFactorsFinset.card := by
    simp [Equiv.Perm.cycleType_def]
  have hpred :
      (∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)) =
        (∑ c ∈ σ.cycleFactorsFinset, c.support.card) - σ.cycleFactorsFinset.card := by
    simpa using
      (Finset.sum_tsub_distrib σ.cycleFactorsFinset
        (f := fun c : Perm α => c.support.card) (g := fun _ => 1)
        (fun c hc =>
          (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1.two_le_card_support.trans' (by omega)))
  rw [Equiv.Perm.sum_cycleType, hcard, ← hsum, ← hpred]

/-- Two points lie in the same block exactly when they are in the same permutation orbit. -/
theorem mem_part_orbitFinpartition_iff (σ : Perm α) [DecidableRel σ.SameCycle] (a b : α) :
    b ∈ (orbitFinpartition σ).part a ↔ σ.SameCycle a b :=
  Finpartition.mem_part_ofSetoid_iff_rel

private theorem support_cycleOf_eq_orbitPart (σ : Perm α)
    (x : α) (hx : x ∈ σ.support) :
    (σ.cycleOf x).support = (orbitFinpartition σ).part x := by
  ext y
  constructor
  · intro hy
    exact (mem_part_orbitFinpartition_iff σ x y).2
      ((Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hx)).1 hy)
  · intro hy
    exact (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hx)).2
      ((mem_part_orbitFinpartition_iff σ x y).1 hy)

private theorem cycleType_sub_eq_sum_orbitFinpartition (σ : Perm α) :
    σ.cycleType.sum - σ.cycleType.card =
      ∑ B ∈ (orbitFinpartition σ).parts, (B.card - 1) := by
  classical
  let P := orbitFinpartition σ
  have hsupport (c : Perm α) (hc : c ∈ σ.cycleFactorsFinset) (x : α)
      (hx : x ∈ c.support) : c.support = P.part x := by
    rw [Equiv.Perm.cycle_is_cycleOf hx hc]
    exact support_cycleOf_eq_orbitPart σ x
      (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx)
  rw [cycleType_sub_eq_sum_cycleFactorsFinset]
  calc
    (∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)) =
        ∑ B ∈ P.parts.filter (fun B => 1 < B.card), (B.card - 1) := by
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
    _ = ∑ B ∈ P.parts, (B.card - 1) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro B hB hn
      have hle : B.card ≤ 1 := by
        by_contra! h
        exact hn (Finset.mem_filter.mpr ⟨hB, h⟩)
      omega

private theorem cycleType_sub_eq_card_sub_card_orbitFinpartition (σ : Perm α) :
    σ.cycleType.sum - σ.cycleType.card =
      Fintype.card α - (orbitFinpartition σ).parts.card := by
  classical
  let P := orbitFinpartition σ
  calc
    σ.cycleType.sum - σ.cycleType.card = ∑ B ∈ P.parts, (B.card - 1) :=
      cycleType_sub_eq_sum_orbitFinpartition σ
    _ = (∑ B ∈ P.parts, B.card) - ∑ _B ∈ P.parts, (1 : ℕ) :=
      Finset.sum_tsub_distrib P.parts
        (f := fun B => B.card) (g := fun _ => 1)
        (fun B hB => Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB))
    _ = Fintype.card α - P.parts.card := by
      rw [P.sum_card_parts]
      simp

/-- All transpositions generate the finite symmetric group. The word length
is Mathlib's ordinary group word length, not a second project-local definition. -/
def transpositionGenerators (α : Type*) [DecidableEq α] [Fintype α] :
    Group.Generators (Perm α) {σ : Perm α // σ.IsSwap} :=
  Group.Generators.ofSet Equiv.Perm.closure_isSwap

private theorem wordLength_swap_le (a b : α) (hab : a ≠ b) :
    (transpositionGenerators α).wordLength (Equiv.swap a b) ≤ 1 := by
  apply ((transpositionGenerators α).wordLength_le_iff (Equiv.swap a b)).mpr
  refine ⟨[(⟨Equiv.swap a b, ⟨a, b, hab, rfl⟩⟩, true)], by simp, ?_⟩
  simp [transpositionGenerators]

private theorem wordLength_cycle_le (σ : Perm α) (hσ : σ.IsCycle) :
    (transpositionGenerators α).wordLength σ ≤ σ.support.card - 1 := by
  obtain ⟨x, hxmem⟩ := hσ.nonempty_support
  have hx := Equiv.Perm.mem_support.mp hxmem
  by_cases hxx : σ (σ x) = x
  · have he := hσ.eq_swap_of_apply_apply_eq_self hx hxx
    rw [he, Equiv.Perm.card_support_swap hx.symm]
    exact wordLength_swap_le x (σ x) hx.symm
  · let τ := Equiv.swap x (σ x) * σ
    have hτ : τ.IsCycle := hσ.swap_mul hx hxx
    have hcard : τ.support.card + 1 = σ.support.card := by
      change (Equiv.swap x (σ x) * σ).support.card + 1 = σ.support.card
      rw [Equiv.Perm.support_swap_mul_eq _ _ hxx, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_add_one (Equiv.Perm.mem_support.mpr hx)]
    have hrec := wordLength_cycle_le τ hτ
    have hmul := (transpositionGenerators α).wordLength_mul_le (Equiv.swap x (σ x)) τ
    have he : Equiv.swap x (σ x) * τ = σ := by simp [τ, ← mul_assoc]
    rw [he] at hmul
    have hs := wordLength_swap_le x (σ x) hx.symm
    have hpos := hτ.two_le_card_support
    omega
termination_by σ.support.card
decreasing_by
  exact Equiv.Perm.card_support_swap_mul hx

private theorem wordLength_le_cycleType_sub (σ : Perm α) :
    (transpositionGenerators α).wordLength σ ≤ σ.cycleType.sum - σ.cycleType.card := by
  refine Equiv.Perm.cycle_induction_on
    (fun τ => (transpositionGenerators α).wordLength τ ≤ τ.cycleType.sum - τ.cycleType.card) σ ?_ ?_ ?_
  · simp
  · intro τ hτ
    simpa [hτ.cycleType] using wordLength_cycle_le τ hτ
  · intro τ υ hdis _ hτ hυ
    have hsum := (transpositionGenerators α).wordLength_mul_le τ υ
    have h₁ := cycleType_card_le_sum τ
    have h₂ := cycleType_card_le_sum υ
    simp only [hdis.cycleType_mul, Multiset.sum_add, Multiset.card_add]
    omega

/-- Multiplication by a transposition can merge at most two old orbit blocks.
The proof keeps every old block except the one containing the second endpoint
and injects those blocks into the new orbit partition. -/
private theorem cycleType_sub_swap_mul_le (σ : Perm α) (a b : α) :
    (Equiv.swap a b * σ).cycleType.sum - (Equiv.swap a b * σ).cycleType.card ≤
      σ.cycleType.sum - σ.cycleType.card + 1 := by
  classical
  let τ : Perm α := Equiv.swap a b * σ
  let P := orbitFinpartition σ
  let Q := orbitFinpartition τ
  let label (x : α) : Finset α :=
    if P.part x = P.part b then P.part a else P.part x
  have hpart (x : α) : P.part (σ x) = P.part x := by
    apply P.part_eq_of_mem (P.part_mem.mpr (by simp))
    exact (mem_part_orbitFinpartition_iff σ x (σ x)).mpr ⟨1, by simp⟩
  have hmerge : label a = label b := by
    by_cases h : P.part a = P.part b <;> simp [label, h]
  have hswap (x : α) : label (Equiv.swap a b x) = label x := by
    by_cases ha : x = a
    · subst x
      simpa only [Equiv.swap_apply_left] using hmerge.symm
    · by_cases hb : x = b
      · subst x
        simpa only [Equiv.swap_apply_right] using hmerge
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hstep (x : α) : label (τ x) = label x := by
    change label (Equiv.swap a b (σ x)) = label x
    rw [hswap]
    simp only [label, hpart]
  have hlabel {x y : α} (h : τ.SameCycle x y) : label x = label y := by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep]
      exact ih
  let rep (B : Finset α) : α := if h : B.Nonempty then Classical.choose h else a
  have hrep (B : Finset α) (hB : B ∈ P.parts) : rep B ∈ B := by
    have hn := P.nonempty_of_mem_parts hB
    simp only [rep, dite_eq_left hn]
    exact Classical.choose_spec hn
  have hinj : (P.parts.erase (P.part b)).card ≤ Q.parts.card := by
    apply Finset.card_le_card_of_injOn (fun B => Q.part (rep B))
    · intro B _
      exact Q.part_mem.mpr (by simp)
    · intro B hB C hC he
      have hB' := Finset.mem_erase.mp hB
      have hC' := Finset.mem_erase.mp hC
      have hsame : τ.SameCycle (rep B) (rep C) := by
        apply (mem_part_orbitFinpartition_iff τ (rep B) (rep C)).mp
        change rep C ∈ Q.part (rep B)
        change Q.part (rep B) = Q.part (rep C) at he
        rw [he]
        exact Q.mem_part_self.mpr (by simp)
      have hBrep := P.part_eq_of_mem hB'.2 (hrep B hB'.2)
      have hCrep := P.part_eq_of_mem hC'.2 (hrep C hC'.2)
      simpa [label, hBrep, hCrep, hB'.1, hC'.1] using hlabel hsame
  rw [Finset.card_erase_of_mem (P.part_mem.mpr (by simp))] at hinj
  have hP := P.card_parts_le_card
  have hQ := Q.card_parts_le_card
  simp only [Finset.card_univ] at hP hQ
  rw [cycleType_sub_eq_card_sub_card_orbitFinpartition,
    cycleType_sub_eq_card_sub_card_orbitFinpartition]
  change Fintype.card α - Q.parts.card ≤ Fintype.card α - P.parts.card + 1
  omega

private theorem cycleType_sub_wordProd_le
    (l : List ({σ : Perm α // σ.IsSwap} × Bool)) :
    ((transpositionGenerators α).wordProd l).cycleType.sum -
      ((transpositionGenerators α).wordProd l).cycleType.card ≤ l.length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨⟨s, hs⟩, b⟩ := g
    obtain ⟨x, y, hxy, rfl⟩ := hs
    have h := cycleType_sub_swap_mul_le ((transpositionGenerators α).wordProd l) x y
    cases b <;> rw [Group.Generators.wordProd_cons] <;>
      exact h.trans (Nat.add_le_add_right ih 1)

/-- Reflection length in a finite symmetric group is the total cycle excess. -/
theorem transposition_wordLength_eq_cycleType_sub (σ : Perm α) :
    (transpositionGenerators α).wordLength σ = σ.cycleType.sum - σ.cycleType.card := by
  apply le_antisymm (wordLength_le_cycleType_sub σ)
  obtain ⟨l, hl, he⟩ := (transpositionGenerators α).exists_isGeodesic σ
  have h := cycleType_sub_wordProd_le l
  rw [he] at h
  rw [← hl.eq, he] at h
  exact h

/-- Reflection length is the sum of the excess sizes of the permutation orbits. -/
theorem transposition_wordLength_eq_sum_orbitFinpartition (σ : Perm α) :
    (transpositionGenerators α).wordLength σ =
      ∑ B ∈ (orbitFinpartition σ).parts, (B.card - 1) :=
  (transposition_wordLength_eq_cycleType_sub σ).trans (cycleType_sub_eq_sum_orbitFinpartition σ)

/-- The reflection-length formula n - c(σ), counting singleton orbits as cycles.
See Petersen and Tenner, *The depth of a permutation*, https://arxiv.org/abs/1202.4765. -/
theorem transposition_wordLength_eq_card_sub_card_orbitFinpartition (σ : Perm α) :
    (transpositionGenerators α).wordLength σ =
      Fintype.card α - (orbitFinpartition σ).parts.card :=
  (transposition_wordLength_eq_cycleType_sub σ).trans
    (cycleType_sub_eq_card_sub_card_orbitFinpartition σ)

/-- The parity of the reflection length agrees with the cycle-type sign exponent. -/
theorem transposition_wordLength_mod_two (σ : Perm α) :
    (σ.cycleType.sum + σ.cycleType.card) % 2 =
      (transpositionGenerators α).wordLength σ % 2 := by
  rw [transposition_wordLength_eq_cycleType_sub]
  have h := cycleType_card_le_sum σ
  omega

end Combinatorics
