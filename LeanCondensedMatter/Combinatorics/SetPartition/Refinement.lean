import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

set_option linter.style.header false

/-!
# Refinement fibers of finite set partitions

Refinements of a partition are independent choices of a partition on every block. This module
contains the structural equivalence, order isomorphism, and finite sums that factor through the
independent refinement fibers, without using Möbius inversion.
-/

variable {α : Type*} [DecidableEq α] {s : Finset α}

noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (Finpartition s) := by
  classical
  exact Fintype.toLocallyFiniteOrder

namespace Finpartition

variable {a : Finset α}

/-- A partition obtained by independently refining every block refines the original partition. -/
theorem bind_le (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) : P.bind Q ≤ P := by
  intro d hd
  obtain ⟨A, hA, hdA⟩ := mem_bind.1 hd
  exact ⟨A, hA, (Q A hA).le hdA⟩

/-- Every block of a non-top partition is a strict subset of its support. -/
theorem part_ssubset_of_ne_top
    {S : Finset α} (π : Finpartition S)
    (hne : π ≠ ⊤) {B : Finset α}
    (hB : B ∈ π.parts) : B ⊂ S := by
  have hsubset : B ⊆ S := π.le hB
  have hproper : B ≠ S := by
    intro hEq
    have htopLe : (⊤ : Finpartition S) ≤ π := by
      intro T hT
      have hT' : T = S :=
        Finset.mem_singleton.mp (Finpartition.parts_top_subset S hT)
      subst T
      exact ⟨B, hB, by simp [hEq]⟩
    exact hne (le_antisymm le_top htopLe)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hproper⟩

/-- Membership in a restricted partition. -/
theorem mem_restrict_iff {P : Finpartition a} {hb : b ≤ a} {d : Finset α} :
    d ∈ (P.restrict hb).parts ↔ d ≠ ⊥ ∧ ∃ A ∈ P.parts, A ⊓ b = d := by
  simp only [restrict, Finset.mem_erase, Finset.mem_image]

/-- Two blocks containing the same nonempty finite set coincide. -/
theorem eq_of_inf_ne_bot {σ : Finpartition a} {A B B' : Finset α} (hB : B ∈ σ.parts)
    (hB' : B' ∈ σ.parts) (hAB : A ≤ B) (hAB' : A ≤ B') (hA : A ≠ ⊥) : B = B' := by
  by_contra hne
  have hdisj : Disjoint B B' := σ.disjoint hB hB' hne
  have hle : A ≤ B ⊓ B' := le_inf hAB hAB'
  rw [hdisj.eq_bot] at hle
  exact hA (bot_unique hle)

/-- Restricting a refinement to every block and binding the results recovers the refinement. -/
theorem bind_restrict_eq_of_le {σ π : Finpartition a} (h : π ≤ σ) :
    σ.bind (fun _B hB => π.restrict (σ.le hB)) = π := by
  ext d
  rw [mem_bind]
  constructor
  · rintro ⟨B, hB, hd⟩
    rw [mem_restrict_iff] at hd
    obtain ⟨hd0, A, hA, rfl⟩ := hd
    obtain ⟨B', hB', hAB'⟩ := h hA
    have hBB' : B = B' := eq_of_inf_ne_bot hB hB' inf_le_right (inf_le_left.trans hAB') hd0
    rwa [hBB', inf_eq_left.2 hAB']
  · intro hd
    obtain ⟨B, hB, hdB⟩ := h hd
    refine ⟨B, hB, ?_⟩
    rw [mem_restrict_iff]
    exact ⟨π.ne_bot hd, d, hd, inf_eq_left.2 hdB⟩

/-- Binding blockwise partitions and restricting to one original block recovers that partition. -/
theorem restrict_bind_eq (σ : Finpartition a) (Q : ∀ B ∈ σ.parts, Finpartition B) {B : Finset α}
    (hB : B ∈ σ.parts) : (σ.bind Q).restrict (σ.le hB) = Q B hB := by
  ext d
  rw [mem_restrict_iff]
  constructor
  · rintro ⟨hd0, A, hA, rfl⟩
    obtain ⟨C, hC, hAC⟩ := mem_bind.1 hA
    have hAleC : A ≤ C := (Q C hC).le hAC
    have hCB : C = B := eq_of_inf_ne_bot hC hB (inf_le_left.trans hAleC) inf_le_right hd0
    subst hCB
    rwa [inf_eq_left.2 hAleC]
  · intro hd
    exact ⟨(Q B hB).ne_bot hd, d, mem_bind.2 ⟨B, hB, hd⟩,
      inf_eq_left.2 ((Q B hB).le hd)⟩

/-- Refinements of `σ` are independent choices of a partition on every block of `σ`. -/
def refinementsEquivFiberPartitions (σ : Finpartition a) :
    {π : Finpartition a // π ≤ σ} ≃ (∀ B : σ.parts, Finpartition (B : Finset α)) where
  toFun π B := π.1.restrict (σ.le B.2)
  invFun Q := ⟨σ.bind (fun B hB => Q ⟨B, hB⟩), bind_le σ _⟩
  left_inv π := Subtype.ext (bind_restrict_eq_of_le π.2)
  right_inv Q := funext fun B => restrict_bind_eq σ (fun C hC => Q ⟨C, hC⟩) B.2

/-- A sum over refinements factors into independent blockwise sums whenever the summand
factors under blockwise binding. The weights need only take values in a commutative semiring. -/
theorem sum_Iic_eq_prod_sum_of_bind {R : Type*} [CommSemiring R]
    (π : Finpartition a) (g : Finpartition a → R)
    (f : ∀ B : π.parts, Finpartition (B : Finset α) → R)
    (h : ∀ Q : ∀ B : π.parts, Finpartition (B : Finset α),
      g (π.bind fun B hB => Q ⟨B, hB⟩) = ∏ B : π.parts, f B (Q B)) :
    (∑ ρ ∈ Finset.Iic π, g ρ) = ∏ B : π.parts, ∑ q : Finpartition (B : Finset α), f B q := by
  classical
  rw [Finset.sum_subtype (Finset.Iic π)
    (fun ρ => (Finset.mem_Iic : ρ ∈ Finset.Iic π ↔ ρ ≤ π)) g,
    ← Equiv.sum_comp (refinementsEquivFiberPartitions π).symm
      (fun ρ : {ρ : Finpartition a // ρ ≤ π} => g ρ.1)]
  calc
    _ = ∑ Q : ∀ B : π.parts, Finpartition (B : Finset α), ∏ B : π.parts, f B (Q B) :=
      Finset.sum_congr rfl fun Q _ => h Q
    _ = _ := (Fintype.prod_sum f).symm

/-- Order-isomorphism form of `refinementsEquivFiberPartitions`. -/
def refinementsOrderIsoFiberPartitions (σ : Finpartition a) :
    {π : Finpartition a // π ≤ σ} ≃o (∀ B : σ.parts, Finpartition (B : Finset α)) where
  toEquiv := refinementsEquivFiberPartitions σ
  map_rel_iff' := by
    intro π π'
    refine ⟨fun h A hA => ?_, fun h B => restrict_mono (σ.le B.2) h⟩
    obtain ⟨B, hB, hAB⟩ := π.2 hA
    have hAmem : A ∈ (π.1.restrict (σ.le hB)).parts := by
      rw [mem_restrict_iff]
      exact ⟨π.1.ne_bot hA, A, hA, inf_eq_left.2 hAB⟩
    obtain ⟨D, hD, hAD⟩ := h ⟨B, hB⟩ hAmem
    have hD' : D ∈ (π'.1.restrict (σ.le hB)).parts := hD
    rw [mem_restrict_iff] at hD'
    obtain ⟨-, C, hC, rfl⟩ := hD'
    exact ⟨C, hC, hAD.trans inf_le_left⟩

/-- A partition restricted to one of its own blocks is the indiscrete partition of that block. -/
theorem restrict_self_part_eq_top (σ : Finpartition a) {B : Finset α} (hB : B ∈ σ.parts) :
    σ.restrict (σ.le hB) = (⊤ : Finpartition B) := by
  apply le_antisymm le_top
  intro D hD
  have hDB : D = B := Finset.mem_singleton.mp (Finpartition.parts_top_subset B hD)
  subst D
  exact ⟨B, mem_restrict_iff.2 ⟨σ.ne_bot hB, B, hB, inf_idem B⟩, le_rfl⟩

/-- A two-element set has only its discrete and indiscrete partitions. -/
theorem eq_bot_or_eq_top_of_card_two {S : Finset α} (hcard : S.card = 2)
    (π : Finpartition S) : π = ⊥ ∨ π = ⊤ := by
  classical
  by_cases h : π = ⊤
  · exact Or.inr h
  · left
    apply le_antisymm _ bot_le
    intro B hB
    have hlt := Finset.card_lt_card (part_ssubset_of_ne_top π h hB)
    have hpos := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
    have hc : B.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨{x}, Finpartition.mem_bot_iff.mpr ⟨x, π.le hB (by simp), rfl⟩, le_rfl⟩

/-- Restriction to the entire support leaves the partition unchanged. -/
theorem restrict_self (ρ : Finpartition a) : ρ.restrict (le_rfl : a ≤ a) = ρ := by
  ext D
  rw [mem_restrict_iff]
  constructor
  · rintro ⟨_, A, hA, h⟩
    rw [inf_eq_left.mpr (ρ.le hA)] at h
    simpa [← h] using hA
  · intro h
    exact ⟨ρ.ne_bot h, D, h, inf_eq_left.mpr (ρ.le h)⟩

end Finpartition
