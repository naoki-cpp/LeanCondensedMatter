import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Orbit partitions and permutation signs

The orbit partition includes singleton fixed points. Each block of size `k` contributes
`k - 1` to the sign exponent, so the total is the cardinality minus the number of blocks.
Mathlib's cycle type omits fixed points, whose contribution is zero.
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

/-- The cycle-type sign exponent has the parity of the cardinality minus the
number of orbits, counting fixed points. -/
theorem cycleType_mod_two_eq_card_sub_card_orbitFinpartition (σ : Perm α) :
    (σ.cycleType.sum + σ.cycleType.card) % 2 =
      (Fintype.card α - (orbitFinpartition σ).parts.card) % 2 := by
  have _ho := orbit_card_le σ
  rw [← cycleType_sub_eq_card_sub_card_orbitFinpartition]
  have h := cycleType_card_le_sum σ
  omega

end Combinatorics
